/-
Route (b1), piece [D], the joint census (`ZkSDTow.JointCensus`) from per-site selections, at the parameter library's
joint draw record `ZkSDRead.jointDrawsAt`.

A joint site's selection `SiteSel` is the selected private table, the slot point and the slot's round challenges
(the inputs of `OwnedSlot.terminalFor` other than the plane). From it:

* `selTerm s plane`: the selected terminal; every field but `eval` is the selection's alone (so `hpubJ` is `rfl`), and
  `eval` is the plane evaluation (`terminalFor_sel`: under `SelOk` it is `terminalFor`'s terminal);
* `SelOk s`: the value-free code checks the selection must pass (`takePreparedTerminal`'s challenge refusal, the owned
  round, `record`'s one slice and log bound, `evalPlaneTable`'s point length and span fit, canonical point);
* `selTerms i s`: the site's projected census terms (`WideExec.projectSite` of `recordOf`), value-free; `jTerms Sel`
  the 54 sites' terms (the `terms` argument of `jointDrawsAt`, so `w` is `initialWeights` of their batch);
* `prepOf msg m`, `buildOf msg m fJ`: the prepared source at an input message and mask pairs, and its filled base data;
* **`joint_claim`**: the joint tower's claim on `buildOf msg m fJ` is `Σ_i batW_i · execTerminals (selTerm ..) m i`
  for EVERY message, mask-pair vector and filler (`initialWeights` dot product, `claimTerms` linearity,
  `JointSiteTrueJ.site_sum`, `JointRecTrueJ.rec_true`);
* **`jointCensusOf u b Sel hsel msg hmsg`**: the census, `JointCensus Dt (astJointRung (jointDrawsAt u b (jTerms Sel)))
  (astJointTail ..)`, with premises only `SelOk` of each site and the message lengths.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a one-word selection passes `SelOk` and its terminal passes
`ChallengesOk`; failure control: the same selection with challenge `1` fails `SelOk`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDTerm
import ZK60Formal.Lib.SegmentRun.JHonest.JointSiteTrueJ
import ZK60Formal.Lib.SegmentRun.JHonest.TowerFirstK

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSDJCen

open Finset
open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.J
open ZK60.J.Run (fromW2 fromW2_w2 termJ)
open ZK60.J.Blk (recordOf mulW w2)
open ZK60.Circuit (GF)
open ZK60.B6b (rowClaim)
open ZK60.B6b.TowerExec (WTerm TermJ claimTerms)
open ZK60.ProtocolClassify (shdP_K shdP_U shdP_hU)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.OwnedSlot (evalPlaneTable terminalFor sourcePlane)
open ZK60.Lib.SegmentRun.JHonest.WideExec (projectSite)
open ZK60.Lib.SegmentRun.JHonest.JointRecTrueJ (fillX rec_true)
open ZK60.Lib.SegmentRun.JHonest.JointSiteTrueJ (site_sum)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (dotK)
open ZK60.Lib.SegmentRun.JTowerSound.TermTab (rawTerms)
open ZK60.Lib.SegmentRun.JPrivacy.TerminalBridge (ChallengesOk execTerminals pairToFp2 SameChallenges)
open ZK60.Lib.SegmentRun.JPrivacy.B1L1Base (JJointBaseData liftB)
open ZK60.Lib.SegmentRun.JPrivacy.AstParams (JointTowerDraws astJointRung astJointTail)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDTow (JointCensus)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDRead (chAt fpAt jointBatPos jointDrawsAt tableOf termsWList batchTerms gJ)

/-! ## 1. A site's selection and its terminal -/

/-- **A joint site's selection**: the selected private table, the slot point and the slot's round challenges. -/
abbrev SiteSel : Type := Priv × List Fp2 × List Fp2

/-- The plane of an input message read by site `i` (`OwnedSlot.sourcePlane`'s words). -/
def planeOf (msg : List Fp) (i : ℕ) : List Fp := (msg.drop (siteRow i * width)).take width

/-- **The selected terminal of a site on a plane**: every field but `eval` from the selection alone; `eval` the plane
evaluation (`0` where it refuses). -/
def selTerm (s : SiteSel) (plane : List Fp) : SelectedTerminal :=
  ⟨s.1.slices.map (fun x => (x.1, w2 x.2)), s.1.log, (claimPoint s.1 s.2.1).map w2,
    s.2.2.take s.1.extRound, s.2.2.getD s.1.extRound Fp2.zero, s.2.2.drop (s.1.extRound + 1),
    (evalPlaneTable plane s.1 (claimPoint s.1 s.2.1)).getD Fp2.zero⟩

/-- **The selection's code checks** (no value read): canonical challenges, none `0` or `1` (`takePreparedTerminal`), the
owned round present, a canonical point with one coordinate per cube bit, the log below `2 ^ 32` and one slice fitting a
plane (`record`, `evalPlaneTable`). -/
def SelOk (s : SiteSel) : Prop :=
  (∀ e ∈ s.2.2, e.Canon) ∧ s.2.2.any (fun e => e.isZero || decide (e = Fp2.one)) = false ∧
    s.1.extRound < s.2.2.length ∧ (∀ x ∈ claimPoint s.1 s.2.1, x.Canon) ∧
    (claimPoint s.1 s.2.1).length = s.1.log ∧ s.1.log < 2 ^ 32 ∧
    ∃ o κ, s.1.slices = [(o, κ)] ∧ o + 2 ^ s.1.log ≤ width

theorem selTerm_before (s : SiteSel) (plane : List Fp) : (selTerm s plane).before = s.2.2.take s.1.extRound := rfl

theorem selTerm_own (s : SiteSel) (plane : List Fp) : (selTerm s plane).own = s.2.2.getD s.1.extRound Fp2.zero := rfl

theorem selTerm_after (s : SiteSel) (plane : List Fp) :
    (selTerm s plane).after = s.2.2.drop (s.1.extRound + 1) := rfl

theorem selTerm_challenges (s : SiteSel) (plane : List Fp) (h : s.1.extRound < s.2.2.length) :
    (selTerm s plane).challenges = s.2.2 := by
  unfold SelectedTerminal.challenges selTerm
  dsimp only
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some, ← List.drop_eq_getElem_cons h,
    List.take_append_drop]

/-- The terminal's challenges pass the code's refusal. -/
theorem selTerm_ok {s : SiteSel} (hs : SelOk s) (plane : List Fp) : ChallengesOk (selTerm s plane) := by
  obtain ⟨hes, hany, hext, -⟩ := hs
  exact ⟨by rw [selTerm_challenges s plane hext]; exact hes, by rw [selTerm_challenges s plane hext]; exact hany⟩

/-- The terminal's evaluation is canonical (with no premise). -/
theorem selTerm_eval_canon (s : SiteSel) (plane : List Fp) : (selTerm s plane).eval.Canon := by
  unfold selTerm
  dsimp only
  cases h : evalPlaneTable plane s.1 (claimPoint s.1 s.2.1) with
  | none => exact Fp2.canon_zero
  | some v => exact SelCheckJ.evalPlaneTable_canon _ _ _ _ h

/-- **Under `SelOk`, on a plane of `width` words, `terminalFor` is `selTerm`.** -/
theorem terminalFor_sel {s : SiteSel} (hs : SelOk s) (plane : List Fp) (hpl : plane.length = width) :
    terminalFor plane s.1 s.2.1 s.2.2 = some (selTerm s plane) := by
  obtain ⟨-, -, hext, -, hlen, -, o, κ, hsl, hfit⟩ := hs
  have he : s.2.2[s.1.extRound]? = some (s.2.2.getD s.1.extRound Fp2.zero) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hext, Option.getD_some]
  have hv : (evalPlaneTable plane s.1 (claimPoint s.1 s.2.1)).isSome = true := by
    unfold evalPlaneTable
    rw [hsl]
    dsimp only
    rw [ite_eq_right (by simp [hlen, hpl, hfit])]
    rfl
  obtain ⟨ev, hev⟩ := Option.isSome_iff_exists.mp hv
  unfold terminalFor selTerm
  rw [he]
  simp only [Option.bind_eq_bind, Option.bind_some, hev, Option.getD_some]

/-! ## 2. The record and the projected terms -/

/-- The record a selection pushes at value `x` (`recordOf` at the selection's point and challenge coefficients). -/
def selRec (s : SiteSel) (x : Fp2) : Option TermClaim :=
  recordOf s.1 (claimPoint s.1 s.2.1) (oneMinusProd s.2.2) (maskCoef s.2.2 s.1.extRound) x

/-- The record's fields at slice `(o, κ)`. -/
def selTcOf (s : SiteSel) (o : ℕ) (κ x : Fp2) : TermClaim :=
  { offset := o, logSize := s.1.log, coef := mulW (w2 κ) (w2 (oneMinusProd s.2.2)),
    point := (claimPoint s.1 s.2.1).map w2, mask := w2 (maskCoef s.2.2 s.1.extRound), value := w2 x }

theorem selRec_eq (s : SiteSel) (o : ℕ) (κ : Fp2) (hsl : s.1.slices = [(o, κ)]) (hlog : s.1.log < 2 ^ 32)
    (x : Fp2) : selRec s x = some (selTcOf s o κ x) := by
  unfold selRec recordOf record
  rw [hsl]
  simp only [List.map_cons, List.map_nil]
  rw [ite_eq_left hlog]
  rfl

/-- The census record at value `x`, total. -/
def selTc (s : SiteSel) (x : Fp2) : TermClaim := (selRec s x).getD ⟨0, 0, (0, 0), [], (0, 0), (0, 0)⟩

/-- **A site's projected census terms** (value-free). -/
def selTerms (i : ℕ) (s : SiteSel) : List TermJ := (projectSite (i, selTc s Fp2.zero)).terms

/-- **The 54 joint sites' terms** (the `terms` argument of `jointDrawsAt`). -/
def jTerms (Sel : Fin sites → SiteSel) : List (List TermJ) := List.ofFn fun i => selTerms i.val (Sel i)

theorem selTerms_eq (i : ℕ) (s : SiteSel) (o : ℕ) (κ : Fp2) (hsl : s.1.slices = [(o, κ)])
    (hlog : s.1.log < 2 ^ 32) (x : Fp2) : selTerms i s = (projectSite (i, selTcOf s o κ x)).terms := by
  unfold selTerms selTc
  rw [selRec_eq s o κ hsl hlog, Option.getD_some]
  rfl

/-- Every projected term of an accepted selection lies inside J's source shape. -/
theorem selTerms_fit {s : SiteSel} (hs : SelOk s) (i : Fin sites) :
    ∀ t ∈ selTerms i.val s, t.row < gJ.rows ∧ t.column + 2 ^ t.log ≤ gJ.width := by
  obtain ⟨-, -, -, -, -, hlog, o, κ, hsl, hfit⟩ := hs
  intro t ht
  rw [selTerms_eq i.val s o κ hsl hlog Fp2.zero] at ht
  have hR : gJ.rows = 28 := by decide
  have hWg : gJ.width = 524288 := by decide
  have hW : width = 524288 := by decide
  have hk : 1 ≤ 2 ^ s.1.log := Nat.one_le_two_pow
  have hi := i.isLt
  have hs54 : sites = 54 := rfl
  rw [hW] at hfit
  rw [hR, hWg]
  simp only [projectSite, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · simp only [termJ, wideOffset, selTcOf, siteRow, hW]
    omega
  · simp only [termJ, maskPair, planes, blocks, hW, pow_zero]
    omega
  · simp only [termJ, maskPair, planes, blocks, hW, pow_zero]
    omega

/-! ## 3. The prepared source at an input message and mask pairs -/

/-- The mask pairs as base words, in site order. -/
def jPairsOf (m : Fin sites → GF × GF) : List (Fp × Fp) := List.ofFn fun i => (Fp.ofGF (m i).1, Fp.ofGF (m i).2)

/-- **The prepared source** at an input message and a mask-pair vector. -/
def prepOf (msg : List Fp) (hmsg : msg.length = planes * width) (m : Fin sites → GF × GF) : PreparedPairSource :=
  ⟨msg, jPairsOf m, hmsg, List.length_ofFn⟩

theorem sourcePlane_prepOf (msg : List Fp) (hmsg : msg.length = planes * width) (m : Fin sites → GF × GF) (i : ℕ) :
    sourcePlane (prepOf msg hmsg m) i = planeOf msg i := rfl

private theorem pairWords_get : ∀ (ps : List (Fp × Fp)) (i : ℕ) (hi : i < ps.length),
    (ps.flatMap fun p => [p.1, p.2])[2 * i]? = some ps[i].1 ∧
      (ps.flatMap fun p => [p.1, p.2])[2 * i + 1]? = some ps[i].2
  | [], i, hi => absurd hi (by simp)
  | p :: ps, 0, _ => by simp
  | p :: ps, j + 1, hi => by
    have ih := pairWords_get ps j (by simp at hi; omega)
    rw [List.flatMap_cons, show 2 * (j + 1) = 2 * j + 2 by ring, show 2 * j + 2 + 1 = 2 * j + 1 + 2 by ring]
    simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem_cons_succ]
    exact ih

private theorem pairWords_length : ∀ ps : List (Fp × Fp), (ps.flatMap fun p => [p.1, p.2]).length = 2 * ps.length
  | [] => rfl
  | p :: ps => by
    rw [List.flatMap_cons, List.length_append, pairWords_length ps, List.length_cons]
    simp only [List.length_cons, List.length_nil]
    ring

/-- **The filled source holds site `i`'s mask pair at its mask-row words.** -/
theorem filled_maskPair (msg : List Fp) (hmsg : msg.length = planes * width) (m : Fin sites → GF × GF)
    (fill : Fin pairFillerCount → Fp) (i : Fin sites) :
    ((prepOf msg hmsg m).filled fill)[(maskPair i.val).1]? = some (Fp.ofGF (m i).1) ∧
      ((prepOf msg hmsg m).filled fill)[(maskPair i.val).2]? = some (Fp.ofGF (m i).2) := by
  have hpl : (jPairsOf m).length = sites := List.length_ofFn
  have hpw : ((jPairsOf m).flatMap fun p => [p.1, p.2]).length = 2 * sites := by
    rw [pairWords_length, hpl]
  obtain ⟨h1, h2⟩ := pairWords_get (jPairsOf m) i.val (by rw [hpl]; exact i.isLt)
  have hget : (jPairsOf m)[i.val]'(by rw [hpl]; exact i.isLt) = (Fp.ofGF (m i).1, Fp.ofGF (m i).2) := by
    simp [jPairsOf]
  rw [hget] at h1 h2
  have hi := i.isLt
  unfold PreparedPairSource.filled PreparedPairSource.packed packOwned maskPair
  simp only [prepOf]
  constructor
  · rw [List.getElem?_append_left (by rw [List.length_append, hmsg, hpw]; omega),
      List.getElem?_append_right (by rw [hmsg]; omega), hmsg, Nat.add_sub_cancel_left]
    exact h1
  · rw [List.getElem?_append_left (by rw [List.length_append, hmsg, hpw]; omega),
      List.getElem?_append_right (by rw [hmsg]; omega), hmsg, Nat.add_assoc, Nat.add_sub_cancel_left]
    exact h2

/-- **The joint base data** at an input message, mask pairs and filler: the filled source, row-major. -/
noncomputable def buildOf (msg : List Fp) (hmsg : msg.length = planes * width) (m : Fin sites → GF × GF)
    (fJ : Fin pairFillerCount → GF) : JJointBaseData :=
  fun r c => (((prepOf msg hmsg m).filled fun k => Fp.ofGF (fJ k)).getD (r.val * width + c.val) Fp.zero).toGF

/-! ## 4. The joint claim -/

theorem fpAt_ofFn (u : ℕ → Dig) (p n : ℕ) :
    fpAt u p n = List.ofFn fun i : Fin n => challengeFp2Of (u (p + i.val)) := by
  apply List.ext_getElem
  · simp [fpAt]
  · intro k h1 h2
    simp [fpAt]

theorem zip_ofFn {α β : Type} {n : ℕ} (f : Fin n → α) (g : Fin n → β) :
    List.zip (List.ofFn f) (List.ofFn g) = List.ofFn fun i => (f i, g i) := by
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp

private theorem sum_flatMap {α β M : Type} [AddCommMonoid M] (f : α → List β) (h : β → M) :
    ∀ ps : List α, ((ps.flatMap f).map h).sum = (ps.map fun p => ((f p).map h).sum).sum
  | [] => rfl
  | p :: ps => by
    rw [List.flatMap_cons, List.map_append, List.sum_append, sum_flatMap f h ps, List.map_cons, List.sum_cons]

/-- The joint batch as one list per site. -/
theorem batchTerms_eq (u : ℕ → Dig) (p : ℕ) (Sel : Fin sites → SiteSel) :
    batchTerms [(0, jTerms Sel)] (fpAt u p sites) =
      (List.ofFn fun i : Fin sites => ((0, selTerms i.val (Sel i)), challengeFp2Of (u (p + i.val)))).flatMap
        fun q => claimTerms q.1.1 q.2 q.1.2 := by
  unfold batchTerms jTerms
  rw [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_ofFn, fpAt_ofFn, zip_ofFn]
  rfl

theorem batch_mem {u : ℕ → Dig} {p : ℕ} {Sel : Fin sites → SiteSel} {t : WTerm}
    (ht : t ∈ batchTerms [(0, jTerms Sel)] (fpAt u p sites)) :
    ∃ i : Fin sites, ∃ m ∈ selTerms i.val (Sel i),
      t = (0 + m.row, m.column, m.log, m.point, (challengeFp2Of (u (p + i.val))).mul m.coef) := by
  rw [batchTerms_eq] at ht
  obtain ⟨q, hq, ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
  unfold claimTerms at ht
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ht
  exact ⟨i, m, hm, rfl⟩

/-- **The joint row claim is the dot product of `w` with the filled source.** -/
theorem rowClaim_dotK (L : List Fp2) (hL : L.length = logicalRows * width) (msg : List Fp)
    (hmsg : msg.length = planes * width) (m : Fin sites → GF × GF) (fJ : Fin pairFillerCount → GF) :
    rowClaim (tableOf L ZK60.J.sourceRung.rows ZK60.J.sourceRung.width) (liftB (buildOf msg hmsg m fJ)) =
      dotK shdP_U L (fillX (prepOf msg hmsg m) fun k => Fp.ofGF (fJ k)) := by
  unfold dotK
  rw [hL, ← TowerDense.sum_rows_cols width _ logicalRows, Finset.sum_range]
  unfold rowClaim
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_range]
  rfl

/-- **The site's batched terms collect its terminal value** on the filled source of any message, mask pairs and fill. -/
theorem site_value {s : SiteSel} (hs : SelOk s) (i : Fin sites) (msg : List Fp) (hmsg : msg.length = planes * width)
    (m : Fin sites → GF × GF) (fill : Fin pairFillerCount → Fp) :
    ((claimTerms 0 Fp2.one (selTerms i.val s)).map
        (TowerDense.termSum shdP_U width (fillX (prepOf msg hmsg m) fill))).sum =
      ((selTerm s (planeOf msg i.val)).value (pairToFp2 (m i))).toK shdP_U := by
  have hs' := hs
  obtain ⟨hes, -, -, hpt, hplen, hlog, o, κ, hsl, -⟩ := hs'
  set T := selTerm s (planeOf msg i.val) with hTdef
  set pair := pairToFp2 (m i) with hpair
  have hpc : pair.Canon := ⟨Fp.ofGF_canon _, Fp.ofGF_canon _⟩
  have hplane : (sourcePlane (prepOf msg hmsg m) i.val).length = width :=
    SelCheckJ.sourcePlane_length _ i.val i.isLt
  have hT : terminalFor (sourcePlane (prepOf msg hmsg m) i.val) s.1 s.2.1 s.2.2 = some T :=
    terminalFor_sel hs _ hplane
  have h01 := filled_maskPair msg hmsg m fill i
  have hRT := rec_true shdP_U shdP_hU (prepOf msg hmsg m) fill i.val i.isLt pair hpc h01.1 h01.2 s.1 s.2.1 s.2.2 T
    hT hes hpt (selTcOf s o κ (T.value pair)) (selRec_eq s o κ hsl hlog (T.value pair))
  have hpl : (selTcOf s o κ (T.value pair)).point.length = (selTcOf s o κ (T.value pair)).logSize := by
    simp only [selTcOf, List.length_map, hplen]
  have hmw : ((claimPoint s.1 s.2.1).map w2).map fromW2 = claimPoint s.1 s.2.1 := by
    rw [List.map_map]
    exact (List.map_congr_left (fun x _ => fromW2_w2 x)).trans (List.map_id _)
  have hpc' : ∀ a ∈ (selTcOf s o κ (T.value pair)).point.map fromW2, a.Canon := by
    intro a ha
    simp only [selTcOf] at ha
    rw [hmw] at ha
    exact hpt a ha
  have hsum := site_sum shdP_U shdP_hU (fillX (prepOf msg hmsg m) fill) (i.val, selTcOf s o κ (T.value pair))
    hpl hpc' hRT
  rw [selTerms_eq i.val s o κ hsl hlog (T.value pair), BlkDotJ.claimTerms_one, List.map_map]
  have hfun : (TowerDense.termSum shdP_U width (fillX (prepOf msg hmsg m) fill) ∘
      ZK60.Lib.SegmentRun.JTowerSound.TermTab.scaleT Fp2.one) =
      TowerDense.termSum shdP_U width (fillX (prepOf msg hmsg m) fill) :=
    funext fun t => BlkDotJ.termSum_scaleOne shdP_U shdP_hU width _ t
  rw [hfun, hsum]
  show (fromW2 (w2 (T.value pair))).toK shdP_U = _
  rw [fromW2_w2]

/-- The claim of a chain with a head rung is the head rung's row claim. -/
theorem claim_cons_eq {a : ZK60.B6b.FoldShape} {l : List ZK60.B6b.FoldShape} {c : ZK60.B6b.BaseShape}
    (r : ZK60.B6b.RungAt shdP_K a (ZK60.B6b.NextIdx l c)) (rest : ZK60.B6b.ChainAt shdP_K l c)
    (D : Fin a.r → Fin a.n → shdP_K) : (ZK60.B6b.ChainAt.cons r rest).claim D = rowClaim r.P.w D := rfl

theorem astJointRung_w (d : JointTowerDraws) : (astJointRung d).P.w = d.w := rfl

theorem jointDrawsAt_w (u : ℕ → Dig) (b : ℕ) (terms : List (List TermJ)) :
    (jointDrawsAt u b terms).w =
      tableOf (termsWList gJ [(0, terms)] (fpAt u (jointBatPos b 0) sites)) ZK60.J.sourceRung.rows
        ZK60.J.sourceRung.width := rfl

theorem execTerminals_at {n : ℕ} (ts : Fin n → SelectedTerminal) (m : Fin n → GF × GF) (i : Fin n) :
    execTerminals shdP_U ts m i = ((ts i).value (pairToFp2 (m i))).toK shdP_U := rfl

theorem chAt_eq (u : ℕ → Dig) (p : ℕ) : chAt u p = (challengeFp2Of (u p)).toK shdP_U := rfl

/-- **The joint claim identity** at the joint draw record of selections `Sel`: for EVERY input message, mask-pair
vector and filler, the tower's claim on the filled source is the batched terminal values. -/
theorem joint_claim (u : ℕ → Dig) (b : ℕ) (Sel : Fin sites → SiteSel) (hsel : ∀ i, SelOk (Sel i))
    (msg : List Fp) (hmsg : msg.length = planes * width) (m : Fin sites → GF × GF)
    (fJ : Fin pairFillerCount → GF) :
    (ZK60.B6b.ChainAt.cons (astJointRung (jointDrawsAt u b (jTerms Sel)))
        (astJointTail (jointDrawsAt u b (jTerms Sel)))).claim (liftB (buildOf msg hmsg m fJ)) =
      ∑ i : Fin sites, chAt u (jointBatPos b i.val) *
        execTerminals shdP_U (fun i => selTerm (Sel i) (planeOf msg i.val)) m i := by
  set ts := batchTerms [(0, jTerms Sel)] (fpAt u (jointBatPos b 0) sites) with hts
  have hb : ∀ t ∈ ts, t.1 < gJ.rows ∧ t.2.1 + 2 ^ t.2.2.1 ≤ gJ.width := by
    intro t ht
    obtain ⟨i, mt, hm, rfl⟩ := batch_mem ht
    obtain ⟨h1, h2⟩ := selTerms_fit (hsel i) i mt hm
    exact ⟨by rw [Nat.zero_add]; exact h1, h2⟩
  have hcan : ∀ t ∈ ts, t.2.2.2.2.Canon := by
    intro t ht
    obtain ⟨i, mt, -, rfl⟩ := batch_mem ht
    exact Fp2.canon_mul _ _
  obtain ⟨L, hL⟩ := BlkDotJ.initialWeights_some gJ ts hb
  have hWL : termsWList gJ [(0, jTerms Sel)] (fpAt u (jointBatPos b 0) sites) = L := by
    unfold termsWList
    rw [← hts, hL, Option.getD_some]
  set fill : Fin pairFillerCount → Fp := fun k => Fp.ofGF (fJ k) with hfill
  obtain ⟨hlen, -, hdot⟩ := TowerDense.dotK_initialWeights shdP_U gJ ts L hL hcan (fillX (prepOf msg hmsg m) fill)
  have hlen' : L.length = logicalRows * width := hlen
  have hgw : gJ.width = width := rfl
  rw [claim_cons_eq, astJointRung_w, jointDrawsAt_w, hWL]
  refine (rowClaim_dotK L hlen' msg hmsg m fJ).trans ?_
  rw [hdot, hts, batchTerms_eq, hgw, sum_flatMap, List.map_ofFn, List.sum_ofFn]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [Function.comp_apply]
  refine (TowerFirstK.claimTerms_sum shdP_U shdP_hU _ _ _ _ _).trans ?_
  rw [site_value (hsel i) i msg hmsg m fill]
  have hp : jointBatPos b 0 + i.val = jointBatPos b i.val := by
    unfold jointBatPos
    omega
  rw [hp, chAt_eq, execTerminals_at]

/-! ## 5. The census -/

/-- **The joint census of selections `Sel`** at the joint draw record `jointDrawsAt u b (jTerms Sel)`, over inputs `Dt`
with messages `msg`. -/
noncomputable def jointCensusOf {Dt : Type} (u : ℕ → Dig) (b : ℕ) (Sel : Fin sites → SiteSel)
    (hsel : ∀ i, SelOk (Sel i)) (msg : Dt → List Fp) (hmsg : ∀ d, (msg d).length = planes * width) :
    JointCensus Dt (astJointRung (jointDrawsAt u b (jTerms Sel))) (astJointTail (jointDrawsAt u b (jTerms Sel))) where
  tsJ d i := selTerm (Sel i) (planeOf (msg d) i.val)
  hevalJ _ _ := selTerm_eval_canon _ _
  hokJ _ i := selTerm_ok (hsel i) _
  hpubJ _ _ _ := ⟨(selTerm_before _ _).trans (selTerm_before _ _).symm,
    (selTerm_own _ _).trans (selTerm_own _ _).symm, (selTerm_after _ _).trans (selTerm_after _ _).symm⟩
  buildJ d m fJ := buildOf (msg d) (hmsg d) m fJ
  batWJ i := chAt u (jointBatPos b i.val)
  hclaimJ fJ d m := joint_claim u b Sel hsel (msg d) (hmsg d) m fJ

theorem jointCensusOf_tsJ {Dt : Type} (u : ℕ → Dig) (b : ℕ) (Sel : Fin sites → SiteSel)
    (hsel : ∀ i, SelOk (Sel i)) (msg : Dt → List Fp) (hmsg : ∀ d, (msg d).length = planes * width) (d : Dt)
    (i : Fin sites) : (jointCensusOf u b Sel hsel msg hmsg).tsJ d i = selTerm (Sel i) (planeOf (msg d) i.val) := rfl

/-- The census's batching weights are the joint draw record's. -/
theorem jointCensusOf_batW {Dt : Type} (u : ℕ → Dig) (b : ℕ) (Sel : Fin sites → SiteSel)
    (hsel : ∀ i, SelOk (Sel i)) (msg : Dt → List Fp) (hmsg : ∀ d, (msg d).length = planes * width) :
    (jointCensusOf u b Sel hsel msg hmsg).batWJ = (jointDrawsAt u b (jTerms Sel)).batW := rfl

/-! ## 6. Non-vacuity -/

/-- A canonical challenge that is neither `0` nor `1`. -/
def nvTwo : Fp2 := ⟨Fp.ofGF (2 : GF), Fp.zero⟩

/-- A one-word table (log `0`, slice `(0, 1)`, owned round `0`). -/
def nvPriv : Priv := ⟨.inp, [(0, Fp2.one)], 0, [], 0, 0⟩

/-- A selection passing every check. -/
def nvSel : SiteSel := (nvPriv, [], [nvTwo])

/-- Failure control: the same selection with challenge `1`. -/
def nvBad : SiteSel := (nvPriv, [], [Fp2.one])

theorem nvSel_ok : SelOk nvSel := by
  have hcp : claimPoint nvPriv [] = [] := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, 0, Fp2.one, rfl, ?_⟩
  rotate_left 2
  · show 0 < 1
    omega
  · intro x hx
    rw [show claimPoint nvSel.1 nvSel.2.1 = [] from hcp] at hx
    cases hx
  · rw [show claimPoint nvSel.1 nvSel.2.1 = [] from hcp]
    rfl
  · show 0 < 2 ^ 32
    exact Nat.two_pow_pos 32
  · show 0 + 2 ^ 0 ≤ width
    unfold width widthLog
    omega
  · intro e he
    simp only [nvSel, List.mem_singleton] at he
    subst he
    exact ⟨Fp.ofGF_canon _, Fp2.canon_zero.1⟩
  · simp only [nvSel]
    decide

theorem nvBad_not : ¬ SelOk nvBad := by
  rintro ⟨-, hany, -⟩
  simp only [nvBad] at hany
  exact absurd hany (by decide)

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := SelOk nvSel
  honestAccepts _ := ChallengesOk (selTerm nvSel []) ∧ (selTerm nvSel []).challenges = [nvTwo] ∧ ¬ SelOk nvBad

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), nvSel_ok, selTerm_ok nvSel_ok [], selTerm_challenges nvSel [] (by show 0 < 1; omega), nvBad_not⟩

end ZK60.Lib.SegmentRun.JPrivacy.ZkSDJCen
