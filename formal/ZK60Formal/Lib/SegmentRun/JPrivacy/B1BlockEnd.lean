/-
Route (b1), D110, item 2c, step 5 (part 2c): the block stage's tower step re-asks the tower opener's own verifier run.

The block stage opens the tower (`QLBlock.towerOpenOC`: the producer, whose last part re-runs the block verifier
`towerVerifyOC` on its own bytes) and then checks it (`QLBlock.towerStepOC`: the same verifier on the same bytes,
claims, transcript, roots and values). The check adds no fresh point: it asks again exactly what the producer's re-run
asked, fresh points included.

* **`againOf T c`** (a twin asked again: each fresh query, the `j`-th counted from `c`, re-asks point `c + j`),
  `toOC_againOf`, `rlog_againOf` (no fresh point), **`honest_againOf`** (honest at every log extending the log after
  the twin's first, honest, run).
* `nav_obindC`, `nav_bindC` (an honest successful bind: its first part is honest, its continuation honest at the
  extended log).
* **`produceBlockTowerT_end`**: on an honest successful run of the block producer's twin (under
  `honest_produceBlockTowerT`'s premises), its verifier re-run, rebuilt from the returned bytes and `BInfo`, is honest
  at a log of length `BInfo.2.2` whose extension by the re-run's fresh points is a prefix of the log after the
  producer.
* **`towerStepT`** (twin of `towerStepOC`: the verifier rebuilt from `BInfo`, asked again from `BInfo.2.2`),
  `toOC_towerStepT`, `rlog_towerStepT` (no fresh point), **`honest_towerStepT`**.

Fixture: the twin of a one-query program asked again names the first count; failure control: named one later it is
not honest.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1Stage

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JPrivacy.B1BlockEnd

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.B6b.TowerExec (Role BlockSrc FirstGeo BlockCfg)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed TowerCoins)
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (NativeConfig)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JPrivacy.QLCommit (treeOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLAuth (replayB baseB)
open ZK60.Lib.SegmentRun.JPrivacy.QLBlock (bG towerStepOC)
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCAuth (b1QBInhabited)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCBlock (towerVerifyT toOC_towerVerifyT)
open ZK60.Lib.SegmentRun.JPrivacy.B1Suffix (LeafCnt)
open ZK60.Lib.SegmentRun.JPrivacy.B1SuffixChain (chainL)
open ZK60.Lib.SegmentRun.JPrivacy.B1Block (BInfo produceBlockTowerT blockTailT honest_produceBlockTowerT)
open ZK60.Lib.SegmentRun.JPrivacy.B1Later (b1_rlog_ret)

/-! ## 1. Re-asking a twin that ran before -/

section Again

variable {Q D α : Type}

/-- **A twin asked again**: every fresh query of `T` (the `j`-th, counted from `c`) re-asks point `c + j`; its
re-queries keep their points. -/
def againOf : TOC Q D α → ℕ → TOC Q D α
  | ret a, _ => ret a
  | fresh q k, c => again c q fun d => againOf (k d) (c + 1)
  | again p q k, c => again p q fun d => againOf (k d) c

theorem toOC_againOf : ∀ (T : TOC Q D α) (c : ℕ), toOC (againOf T c) = toOC T
  | ret _, _ => rfl
  | fresh q k, c => by
    show OC.ask q (fun d => toOC (againOf (k d) (c + 1))) = OC.ask q fun d => toOC (k d)
    congr 1
    funext d
    exact toOC_againOf (k d) (c + 1)
  | again p q k, c => by
    show OC.ask q (fun d => toOC (againOf (k d) c)) = OC.ask q fun d => toOC (k d)
    congr 1
    funext d
    exact toOC_againOf (k d) c

theorem rlog_againOf (H : Q → D) : ∀ (T : TOC Q D α) (c : ℕ), rlog H (againOf T c) = []
  | ret _, _ => rfl
  | fresh q k, c => rlog_againOf H (k (H q)) (c + 1)
  | again _ q k, c => rlog_againOf H (k (H q)) c

/-- **Asking an honest twin again is honest** at every log extending the log after its first run. -/
theorem honest_againOf [Inhabited Q] (H : Q → D) : ∀ (T : TOC Q D α) (log₀ log : List Q), Honest H T log₀ →
    log₀ ++ rlog H T <+: log → Honest H (againOf T log₀.length) log
  | ret _, _, _, _, _ => trivial
  | fresh q k, log₀, log, hT, hpre => by
    obtain ⟨u, rfl⟩ := hpre
    refine ⟨by simp [rlog], ?_, ?_⟩
    · show (log₀ ++ (q :: rlog H (k (H q))) ++ u).getD log₀.length default = q
      simp
    · have ih := honest_againOf H (k (H q)) (log₀ ++ [q]) _ hT
        ⟨u, by show (log₀ ++ [q]) ++ rlog H (k (H q)) ++ u = log₀ ++ (q :: rlog H (k (H q))) ++ u; simp⟩
      rwa [List.length_append, List.length_singleton] at ih
  | again p q k, log₀, log, ⟨hp, hq, hT⟩, hpre => by
    refine ⟨lt_of_lt_of_le hp ((List.prefix_append _ _).trans hpre).length_le, ?_,
      honest_againOf H (k (H q)) log₀ log hT hpre⟩
    obtain ⟨u, rfl⟩ := hpre
    rw [List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_left hp, ← List.getD_eq_getElem?_getD, hq]

end Again
/-! ## 2. Navigating an honest successful bind -/

section Nav

variable {Q D α β : Type} [Inhabited Q]

theorem nav_obindC (H : Q → D) {t : TOC Q D (Option α)} {c : ℕ} {k : α → ℕ → TOC Q D (Option β)} {L : List Q}
    {y : β} (Hh : Honest H (obindC t c k) L) (Hr : (obindC t c k).run H = some y) :
    ∃ a, t.run H = some a ∧ Honest H t L ∧ Honest H (k a (c + (rlog H t).length)) (L ++ rlog H t) ∧
      (k a (c + (rlog H t).length)).run H = some y ∧
      rlog H (obindC t c k) = rlog H t ++ rlog H (k a (c + (rlog H t).length)) := by
  rw [run_obindC] at Hr
  rw [honest_obindC] at Hh
  cases ht : t.run H with
  | none =>
    rw [ht] at Hr
    cases Hr
  | some a =>
    rw [ht] at Hr
    exact ⟨a, rfl, Hh.1, Hh.2 a ht, Hr, by rw [rlog_obindC, ht]; rfl⟩

theorem nav_bindC (H : Q → D) {t : TOC Q D α} {c : ℕ} {k : α → ℕ → TOC Q D β} {L : List Q} {y : β}
    (Hh : Honest H (bindC t c k) L) (Hr : (bindC t c k).run H = y) :
    Honest H (k (t.run H) (c + (rlog H t).length)) (L ++ rlog H t) ∧
      (k (t.run H) (c + (rlog H t).length)).run H = y ∧
      rlog H (bindC t c k) = rlog H t ++ rlog H (k (t.run H) (c + (rlog H t).length)) := by
  rw [run_bindC] at Hr
  rw [honest_bindC] at Hh
  exact ⟨Hh.2, Hr, rlog_bindC H t c k⟩

end Nav

/-! ## 3. The producer's verifier re-run -/

section End

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- The block verifier's twin rebuilt from the producer's position information. -/
def verifyOfInfo (tags : Role → MTag) (G : FirstGeo) (C : BlockCfg) (claims : BlockSrc) (outer : Tr)
    (aRoot hRoot : Dig) (va vh : List Fp2) (bytes : List UInt8) (bi : BInfo) : TOC (QB L) Dig (Option Tr) :=
  towerVerifyT lo tags G C claims outer aRoot hRoot va vh bytes bi.1.1 bi.1.2.1 bi.1.2.2.1 bi.1.2.2.2
    (fun _ => chainL bi.2.1.1 (replayB lo.bd ⟨C.later.w2, C.later.w3⟩))
    (fun _ => chainL bi.2.1.2.1 (replayB lo.bd ⟨C.later.w3, C.later.w4⟩))
    (fun _ => chainL bi.2.1.2.2 (baseB lo.bd C.later.w4))

/-- **The producer's verifier re-run, rebuilt from its result, was honest** at a log of length `BInfo.2.2`, and its
fresh points follow it inside the log after the producer. -/
theorem produceBlockTowerT_end (Gr : QB L → Dig) (tags : Role → MTag) (G : FirstGeo) (C : BlockCfg)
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
    (h64 : 64 ≤ L) (hd : C.later.w2.codeLog ≤ 64 ∧ C.later.w3.codeLog ≤ 64 ∧ C.later.w4.codeLog ≤ 64)
    (out : (List UInt8 × Tr) × BInfo)
    (hrun : (produceBlockTowerT lo tags G C a h claims outer coins offA offH cL c).run Gr = some out) :
    ∃ L9 : List (QB L), L9.length = out.2.2.2 ∧
      Honest Gr (verifyOfInfo lo tags G C claims outer a.oracle.root h.oracle.root (claims.a.map Prod.snd)
        (claims.h.map Prod.snd) out.1.1 out.2) L9 ∧
      L9 ++ rlog Gr (verifyOfInfo lo tags G C claims outer a.oracle.root h.oracle.root (claims.a.map Prod.snd)
        (claims.h.map Prod.snd) out.1.1 out.2) <+:
        log ++ rlog Gr (produceBlockTowerT lo tags G C a h claims outer coins offA offH cL c) := by
  have Hh := honest_produceBlockTowerT lo Gr tags G C a h claims outer coins offA offH cL N c log hc hdA hdH hrA hrH
    hlogA hlogH hLC hNA hNH hN2 hN3 hN4 hNM h64 hd
  unfold produceBlockTowerT at Hh hrun ⊢
  split_ifs at Hh hrun ⊢ with g1 g2
  swap
  · cases hrun
  swap
  · cases hrun
  obtain ⟨_, -, -, Hh, hrun, hr1⟩ := nav_obindC Gr Hh hrun
  obtain ⟨_, -, -, Hh, hrun, hr2⟩ := nav_obindC Gr Hh hrun
  obtain ⟨Hh, hrun, hr3⟩ := nav_bindC Gr Hh hrun
  obtain ⟨_, -, -, Hh, hrun, hr4⟩ := nav_obindC Gr Hh hrun
  obtain ⟨_, -, -, Hh, hrun, hr5⟩ := nav_obindC Gr Hh hrun
  obtain ⟨_, -, -, Hh, hrun, hr6⟩ := nav_obindC Gr Hh hrun
  obtain ⟨_, -, -, Hh, hrun, hr7⟩ := nav_obindC Gr Hh hrun
  obtain ⟨_, -, -, Hh, hrun, hr8⟩ := nav_obindC Gr Hh hrun
  obtain ⟨Hh, hrun, hr9⟩ := nav_bindC Gr Hh hrun
  obtain ⟨_, -, -, Hh, hrun, hr10⟩ := nav_obindC Gr Hh hrun
  obtain ⟨_, -, -, Hh, hrun, hr11⟩ := nav_obindC Gr Hh hrun
  unfold blockTailT at Hh hrun
  obtain ⟨_, -, -, Hh, hrun, hr12⟩ := nav_obindC Gr Hh hrun
  obtain ⟨_, -, -, Hh, hrun, hr13⟩ := nav_obindC Gr Hh hrun
  obtain ⟨_, -, -, Hh, hrun, hr14⟩ := nav_obindC Gr Hh hrun
  split_ifs at Hh hrun hr14 with g3
  swap
  · cases hrun
  obtain ⟨endTr, -, HT, -, hrun, hr15⟩ := nav_obindC Gr Hh hrun
  cases hrun
  refine ⟨_, ?_, HT, ?_⟩
  · simp only [List.length_append, hc, b1_rlog_ret, List.length_nil]
    omega
  · rw [hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10, hr11]
    unfold blockTailT
    rw [hr12, hr13, hr14, hr15]
    simp only [List.append_assoc, b1_rlog_ret, List.append_nil]
    exact List.prefix_refl _

end End

/-! ## 4. The tower step -/

section Step

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- **The tower step's twin** (`towerStepOC`): the block verifier rebuilt from the opener's `BInfo`, asked again from
`BInfo.2.2`. -/
def towerStepT (C : NativeConfig) (ar hr : Dig) (ac hc : List Block.ZClaim) (bytes : List UInt8) (t : Tr)
    (bi : BInfo) : TOC (QB L) Dig (Option Tr) :=
  match splitLast hc with
  | none => ret none
  | some (hs, bal) =>
    if balanceOk bal = true then
      match BlockSources.mapShieldClaims ac hs bal with
      | none => ret none
      | some sc => againOf (verifyOfInfo lo C.towerTags (bG C) (jCfgV2 C.blockKey C.nttLog) sc t ar hr
          (ac.map Block.ZClaim.value) (hs.map Block.ZClaim.value ++ [Fp2.zero]) bytes bi) bi.2.2
    else ret none

theorem toOC_towerStepT (C : NativeConfig) (ar hr : Dig) (ac hc : List Block.ZClaim) (bytes : List UInt8) (t : Tr)
    (bi : BInfo) : toOC (towerStepT lo C ar hr ac hc bytes t bi) = towerStepOC lo C ar hr ac hc bytes t := by
  unfold towerStepT towerStepOC
  rcases splitLast hc with _ | ⟨hs, bal⟩
  · rfl
  · dsimp only
    split_ifs
    · rcases BlockSources.mapShieldClaims ac hs bal with _ | sc
      · rfl
      · exact (toOC_againOf _ _).trans (toOC_towerVerifyT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    · rfl

/-- **The tower step adds no fresh point.** -/
theorem rlog_towerStepT (Gr : QB L → Dig) (C : NativeConfig) (ar hr : Dig) (ac hc : List Block.ZClaim)
    (bytes : List UInt8) (t : Tr) (bi : BInfo) : rlog Gr (towerStepT lo C ar hr ac hc bytes t bi) = [] := by
  unfold towerStepT
  rcases splitLast hc with _ | ⟨hs, bal⟩
  · rfl
  · dsimp only
    split_ifs
    · rcases BlockSources.mapShieldClaims ac hs bal with _ | sc
      · rfl
      · exact rlog_againOf Gr _ _
    · rfl

/-- **The tower step's twin is honest** when the rebuilt verifier ran honestly before, at a log of length
`BInfo.2.2` whose extension by its fresh points is a prefix of `log`. -/
theorem honest_towerStepT (Gr : QB L → Dig) (C : NativeConfig) (ar hr : Dig) (ac hc : List Block.ZClaim)
    (bytes : List UInt8) (t : Tr) (bi : BInfo) (log : List (QB L))
    (hT : ∀ hs bal sc, splitLast hc = some (hs, bal) → BlockSources.mapShieldClaims ac hs bal = some sc →
      ∃ L9 : List (QB L), L9.length = bi.2.2 ∧
        Honest Gr (verifyOfInfo lo C.towerTags (bG C) (jCfgV2 C.blockKey C.nttLog) sc t ar hr
          (ac.map Block.ZClaim.value) (hs.map Block.ZClaim.value ++ [Fp2.zero]) bytes bi) L9 ∧
        L9 ++ rlog Gr (verifyOfInfo lo C.towerTags (bG C) (jCfgV2 C.blockKey C.nttLog) sc t ar hr
          (ac.map Block.ZClaim.value) (hs.map Block.ZClaim.value ++ [Fp2.zero]) bytes bi) <+: log) :
    Honest Gr (towerStepT lo C ar hr ac hc bytes t bi) log := by
  unfold towerStepT
  rcases hsl : splitLast hc with _ | ⟨hs, bal⟩
  · trivial
  · dsimp only
    split_ifs
    · rcases hm : BlockSources.mapShieldClaims ac hs bal with _ | sc
      · trivial
      · obtain ⟨L9, hl, hH, hp⟩ := hT hs bal sc hsl hm
        rw [← hl]
        exact honest_againOf Gr _ L9 log hH hp
    · trivial

end Step

/-! ## 5. Fixture and failure control -/

section NonVac

/-- A one-query program. -/
def b1beT : TOC Bool Bool Bool := fresh true ret

/-- **Fixture**: the one-query twin asked again from count `0` is honest after its first run. -/
theorem b1be_again_ok (H : Bool → Bool) : Honest H (againOf b1beT 0) [true] := by
  refine ⟨by simp, by simp, trivial⟩

/-- **Failure control**: named one later, the re-ask is not honest. -/
theorem b1be_again_shift (H : Bool → Bool) : ¬ Honest H (againOf b1beT 1) [true] := by
  intro h
  exact absurd h.1 (by simp)

/-- **Non-vacuity**: a one-query twin asked again from the first count is honest after its first run, and from the
next count it is not. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises c := c = 0
  honestAccepts c := ∀ H : Bool → Bool, Honest H (againOf b1beT c) [true] ∧ ¬ Honest H (againOf b1beT (c + 1)) [true]

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(0 : ℕ), rfl, fun H => ⟨b1be_again_ok H, b1be_again_shift H⟩⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.B1BlockEnd
