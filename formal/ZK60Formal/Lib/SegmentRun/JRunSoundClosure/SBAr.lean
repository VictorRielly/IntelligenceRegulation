/-
Profile J v2 (D109), lane J7b, ruling (b) on FINDING J7b-hR1, part 2: **the reader fact `hR` outside the census guard**.

On the recording census replay `A.bind (RbC2 ..)` at the joint geometry, with the joint bind accepted, the labelled
census reader (`SBLb.tsRdSL`) at the child header `SBLc.hdrC` (anchor position `1`, label: the joint key's
`joint-classifier-outer-anchor`) returns the run's `claimBatch` terms, outside `SBUz2.XcZ2`:

* `keyBytes_app_inj`, **`absK_key`** (an absorb under the joint key's label is asked under the joint key),
  `msg_take32`, **`name_link`** (a plain link query names its predecessor digest), **`absK_link_none`** (a plain link
  query under another label reads nothing);
* `opsToIts_std`, `sqRangeIts_std`, **`bindSitesOps_lbl`** (no bind absorb uses the anchor label), `chainLogSeg_mem`,
  `chainSeg_snd_acc`, `hdrC_anchor`;
* **`tsRdSL_bind`**: the reader fact. Cases on where the labelled cut lands: in the prover's log (then either the
  bind's last squeeze is asked after the prover's absorb, `SBLb.predWR'_of_absPre`, inside `XcZ2`; or the whole bind
  chain is asked before it, `SBLb.segQs_take`), never in the replay's or the bind's own queries (other keys / other
  labels), else after the bind chain (`SBLb.cut_holds`); then `FirstJointJCov.bindJointOC_chain`'s trace-back on the
  cut (answers, no collision by `¬ XcZ2`).

Premises: public facts on the run (the replay's keys avoid the joint key, as `SBCoT.hPreK2S` at S; the replay's sites
are a projected census, `heval`, as `RunTrace` gives at S; the census encoder's link and start, `rfl` at
`FirstJointJCov.forestJ1`), `A.Bounded qa`. None carries a conclusion.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the joint key's anchor label differs from every other key's label of
the same text and from the unkeyed one; failure control: the same key and label coincide.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBLb
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBLc
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBPe
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBAr

open ZK60 ZK60.Sound ZK60.Exec ZK60.J ZK60.J.Run
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (ChainEncF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JTowerSound.LaterCut (absK)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov (R_J Ks_J chainSeg chainSegQs chainLogSeg chainSeg_snoc
  chainSeg_append chainSegQs_snoc chainSegQs_append chainLogSeg_fst opsToIts sqRangeIts squeezeIt bindSitesOps siteAbsOps termAbsOps
  jointChildOps bindJointOC bindJointOC_chain)
open ZK60.Lib.SegmentRun.JHonest.WideExec (projectWide)
open ZK60.Lib.SegmentRun.JHonest.OutWire (shield3bOutJointGeo)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (AuOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRb2 (PreOut2 RbC2 RbC2_log)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBUz2 (XcZ2 noCollL_prefix)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBPw (PredWR' digs3)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PredW (digs2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLb (tsRdSL tsLCL tsRdSL_eq predWR'_of_absPre segQs_take cut_holds)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLc (hdrC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLr (ancTs)

/-! ## 1. Keys, labels and names of link queries -/

section Lbl

variable {L : ℕ}

/-- A keyed label under the joint key determines the key and the label text. -/
theorem keyBytes_app_inj {k : Option Dig} {kJ : Dig} {l l0 : List UInt8} (h : keyBytes k ++ l = keyBytes (some kJ) ++ l0) :
    k = some kJ ∧ l = l0 := by
  cases k with
  | none => simp [keyBytes] at h
  | some k =>
    simp only [keyBytes, List.cons_append, List.cons.injEq, true_and] at h
    have hl := List.append_inj h (by rw [List.Vector.toList_length, List.Vector.toList_length])
    exact ⟨congrArg some (List.Vector.toList_injective hl.1), hl.2⟩

/-- **An absorb under the joint key's label is asked under the joint key.** -/
theorem absK_key (kJ : Dig) (l0 : List UInt8) (y : QB L) (r : Dig) (h : absK (keyBytes (some kJ) ++ l0) y = some r) :
    y.1 = some kJ := by
  unfold absK at h
  split at h
  · rename_i l x _ hd
    by_cases hl : keyBytes y.1 ++ l = keyBytes (some kJ) ++ l0
    · exact (keyBytes_app_inj hl).1
    · simp [hl] at h
  all_goals cases h

/-- A chain input starts with its state digest. -/
theorem msg_take32 (d : Dig) (ti : TItem) : (ti.msg d).take 32 = d.toList := by
  cases ti with
  | absorb l x => exact List.take_left' (List.Vector.toList_length d)
  | squeeze c => exact List.take_left' (List.Vector.toList_length d)

variable {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
  (hC_link : ∀ d (it : ItF R_J Ks_J L), (C.link d it).1 = it.1.1.nkey ∧ (C.link d it).2.1 = NIt.nbytes d it.1.1)

include hC_link in
/-- **A plain link query names its predecessor digest.** -/
theorem name_link (d : Dig) (it : ItF R_J Ks_J L) (k : Option Dig) (ti : TItem) (hit : it.1.1 = .std k ti) (x : Dig) :
    d ∈ digs3 (C.link d it, x) := by
  unfold digs3 digs2
  refine List.mem_append_left _ (List.mem_append_left _ ?_)
  have hb : (C.link d it).2.1 = ti.msg d := by
    rw [(hC_link d it).2, hit]
    rfl
  show d ∈ (digOf? (((C.link d it).2.1).take 32)).toList
  rw [hb, msg_take32, digOf?_toList]
  exact List.mem_singleton_self _

include hC_link in
/-- **A plain link query under another label reads nothing under the joint key's label `l0`.** -/
theorem absK_link_none (kJ : Dig) (l0 : List UInt8) (d : Dig) (it : ItF R_J Ks_J L) (k : Option Dig) (ti : TItem)
    (hit : it.1.1 = .std k ti) (hti : ∀ l x, ti = .absorb l x → l ≠ l0) :
    absK (keyBytes (some kJ) ++ l0) (C.link d it) = none := by
  have hok : ti.Ok := by
    obtain ⟨⟨n, hfit⟩, _⟩ := it
    dsimp only at hit
    subst hit
    exact hfit.1
  have hb : (C.link d it).2.1 = (⟨ti, hok⟩ : It).1.msg d := by
    rw [(hC_link d it).2, hit]
    rfl
  have hk : (C.link d it).1 = k := by
    rw [(hC_link d it).1, hit]
    rfl
  unfold absK
  rw [hb, decodeLink_msg, hk]
  cases ti with
  | squeeze c => rfl
  | absorb l x =>
    dsimp only
    rw [if_neg]
    intro he
    exact hti l x rfl (keyBytes_app_inj he).2

end Lbl

/-! ## 2. The bind's items and logs -/

section Its

variable {L : ℕ}

/-- The items of an operation list are plain items under its key, absorbing only the list's absorbs. -/
theorem opsToIts_std (k : Option Dig) :
    ∀ (ops : List Op) (hb : ∀ o ∈ ops, match o with
        | .absorb l x => l.length < 2 ^ 64 ∧ x.length < 2 ^ 64 ∧ 48 + l.length + x.length ≤ L
        | .squeeze => 48 ≤ L),
      ∀ it ∈ opsToIts k ops hb, ∃ ti, it.1.1 = .std k ti ∧ ∀ l x, ti = .absorb l x → Op.absorb l x ∈ ops := by
  intro ops
  induction ops with
  | nil => intro _ it hit; cases hit
  | cons o ops ih =>
    intro hb it hit
    cases o with
    | absorb l x =>
      simp only [opsToIts, List.mem_cons] at hit
      rcases hit with rfl | hit'
      · refine ⟨.absorb l x, rfl, fun l' x' h => ?_⟩
        cases h
        exact List.mem_cons_self
      · obtain ⟨ti, h1, h2⟩ := ih _ it hit'
        exact ⟨ti, h1, fun l' x' h => List.mem_cons_of_mem _ (h2 l' x' h)⟩
    | squeeze =>
      simp only [opsToIts, List.mem_cons] at hit
      rcases hit with rfl | hit'
      · exact ⟨.squeeze _, rfl, fun l' x' h => by cases h⟩
      · obtain ⟨ti, h1, h2⟩ := ih _ it hit'
        exact ⟨ti, h1, fun l' x' h => List.mem_cons_of_mem _ (h2 l' x' h)⟩

/-- The squeeze range's items are plain squeezes under its key. -/
theorem sqRangeIts_std (hL48 : 48 ≤ L) (k : Option Dig) (c0 : UInt64) (n : ℕ) :
    ∀ it ∈ sqRangeIts (L := L) hL48 k c0 n, ∃ c, it.1.1 = .std k (.squeeze c) := by
  intro it hit
  simp only [sqRangeIts, List.mem_map] at hit
  obtain ⟨j, _, rfl⟩ := hit
  exact ⟨_, rfl⟩

/-- **No bind absorb uses the anchor label.** -/
theorem bindSitesOps_lbl (wc : List SiteJ) (root : Dig) :
    ∀ l x, Op.absorb l x ∈ bindSitesOps wc root → l ≠ ascii "joint-classifier-outer-anchor" := by
  have key : ∀ o ∈ bindSitesOps wc root,
      match o with | .absorb l _ => l ≠ ascii "joint-classifier-outer-anchor" | .squeeze => True := by
    intro o ho
    unfold bindSitesOps at ho
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at ho
    rcases ho with (rfl | rfl) | ⟨⟨s, idx⟩, _, hs⟩
    · dsimp only; decide +kernel
    · dsimp only; decide +kernel
    · unfold siteAbsOps at hs
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hs
      rcases hs with (rfl | rfl | rfl) | ⟨m, _, htm⟩
      · dsimp only; decide +kernel
      · dsimp only; decide +kernel
      · dsimp only; decide +kernel
      · unfold termAbsOps at htm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at htm
        rcases htm with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide +kernel)
  intro l x h
  exact key _ h

variable {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)

/-- Every entry of a chain segment's log is a link query of one of its items. -/
theorem chainLogSeg_mem (G : QB L → Dig) :
    ∀ (its : List (ItF R_J Ks_J L)) (d : Dig), ∀ e ∈ chainLogSeg C G d its, ∃ d', ∃ it ∈ its, e.1 = C.link d' it := by
  intro its
  induction its with
  | nil => intro d e he; cases he
  | cons it its ih =>
    intro d e he
    rw [chainLogSeg, List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨d, it, List.mem_cons_self, rfl⟩
    · obtain ⟨d', it', hit', he'⟩ := ih _ e he
      exact ⟨d', it', List.mem_cons_of_mem _ hit', he'⟩

/-- A segment's last digest does not depend on the accumulator. -/
theorem chainSeg_snd_acc (G : QB L → Dig) :
    ∀ (its : List (ItF R_J Ks_J L)) (τ1 τ2 : List (ItF R_J Ks_J L × Dig)) (d : Dig),
      (chainSeg C G τ1 d its).2 = (chainSeg C G τ2 d its).2 := by
  intro its
  induction its with
  | nil => intro τ1 τ2 d; rfl
  | cons it its ih => intro τ1 τ2 d; exact ih _ _ _

end Its

/-- **The child header's anchor**: at position `1`, the absorb of the trial's state under the joint key's
`joint-classifier-outer-anchor`. -/
theorem hdrC_anchor {L : ℕ} (G : QB L → Dig) (kJ key root : Dig) (trial : Tr) :
    ∃ d, (hdrC G kJ key root trial)[1]? =
      some (TItem.absorb (keyBytes (some kJ) ++ ascii "joint-classifier-outer-anchor") trial.state.toList, d) :=
  ⟨_, rfl⟩

/-! ## 3. The reader fact -/

section Main

variable {L : ℕ} {σ : Type}

/-- **THE READER FACT `hR` OUTSIDE `XcZ2`**: on the recording census replay with the joint bind accepted, the labelled
census reader at the child header returns the run's `claimBatch` terms, at every extension of the run's log. -/
theorem tsRdSL_bind (hL384 : 384 ≤ L) (hLJ : (startMsg (ascii jointOpening)).length ≤ L)
    {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (hC_link : ∀ d (it : ItF R_J Ks_J L), (C.link d it).1 = it.1.1.nkey ∧ (C.link d it).2.1 = NIt.nbytes d it.1.1)
    (i0 : ι) (kJ : Dig) (hC_start : C.start i0 = (some kJ, ⟨startMsg (ascii jointOpening), hLJ⟩))
    (au : AuOC L) (tags : Role → MTag) (Cf : JointCfg) (nL : ℕ)
    (P2 : σ × List (List UInt8) → OC (QB L) Dig (Option PreOut2))
    (A : OC (QB L) Dig (σ × List (List UInt8))) (qa : ℕ) (hA : A.Bounded qa)
    (rt : List (QB L × Dig) → Option Dig) (G : QB L → Dig)
    (hnx : ¬ XcZ2 au tags Cf nL P2 kJ shield3bOutJointGeo A qa rt G)
    (hPreK : ∀ e ∈ ((P2 (A.run G)).runLog G).2, e.1.1 ≠ some kJ)
    (x : PreOut2) (hx : (P2 (A.run G)).run G = some x)
    (c : ZK60.J.Census) (heval : projectWide c = some x.2.2.1)
    (key : Dig) (hkey : x.1.key = some key) (trial child : Tr) (ws : List Fp2)
    (hbind : bindJoint (liftH G) kJ shield3bOutJointGeo 54 x.1 x.2.1 x.2.2.1 = some (trial, child, ws))
    (s : Shp) (R : List (QB L × Dig)) :
    ∀ tgt ts, claimBatch s.rowVars s.width true [(0, x.2.2.1.map fun c => (c.terms, c.value))] ws = some (tgt, ts) →
      tsRdSL (A.bind (RbC2 au tags Cf nL P2 kJ shield3bOutJointGeo)) C s 1
        (((A.bind (RbC2 au tags Cf nL P2 kJ shield3bOutJointGeo)).runLog G).2 ++ R)
        (hdrC G kJ key x.2.1 trial) = some ts := by
  intro tgt ts hcb
  obtain ⟨d, hd⟩ := hdrC_anchor G kJ key x.2.1 trial
  rw [tsRdSL_eq _ C s 1 _ _ _ _ d trial.state hd (digOf?_toList _), proverLog_runLog]
  obtain ⟨hb_sites, hb_ch, it0, tail, ws_digs, _, _, _, _, htrial, _, _, _, _, hws, _, _, _, _, hlog, _, htb⟩ :=
    bindJointOC_chain C G hC_link hL384 hLJ i0 kJ hC_start c x.2.2.1 heval x.1 key hkey x.2.1 trial child ws hbind
  have hP : ∀ e ∈ ((A.bind (RbC2 au tags Cf nL P2 kJ shield3bOutJointGeo)).runLog G).2, e.2 = G e.1 :=
    OC.runLog_answer G _
  have hnp : ¬ PredWR' qa rt ((A.bind (RbC2 au tags Cf nL P2 kJ shield3bOutJointGeo)).runLog G).2 :=
    fun h => hnx (Or.inl h)
  have hnc : NoCollL ((A.bind (RbC2 au tags Cf nL P2 kJ shield3bOutJointGeo)).runLog G).2 := by
    by_contra h
    exact hnx (Or.inr h)
  have hAq : (A.runLog G).2.length ≤ qa := OC.runLog_length_le G A qa hA
  have hLg : ((A.bind (RbC2 au tags Cf nL P2 kJ shield3bOutJointGeo)).runLog G).2
      = (A.runLog G).2 ++ (((P2 (A.run G)).runLog G).2
          ++ (chainLogSeg C G x.1.state (opsToIts (some key) (bindSitesOps x.2.2.1 x.2.1) hb_sites)
            ++ chainLogSeg C G (chainSeg C G [] x.1.state (opsToIts (some key) (bindSitesOps x.2.2.1 x.2.1) hb_sites)).2
              (sqRangeIts (by omega : 48 ≤ L) (some key) x.1.counter 54)))
        ++ ([(C.start i0, G (C.start i0))]
          ++ chainLogSeg C G (G (C.start i0))
            (opsToIts (some kJ) (jointChildOps kJ key shield3bOutJointGeo x.2.1 trial) hb_ch)
          ++ ZK60.Lib.SegmentRun.JRunSoundClosure.SBRb2.extLog au tags Cf nL P2 kJ shield3bOutJointGeo (A.run G) G) := by
    rw [OC.runLog_bind, RbC2_log (au := au) (tags := tags) (C := Cf) (nL := nL) (P2 := P2) (kJ := kJ)
      (J := shield3bOutJointGeo),
      ZK60.Lib.SegmentRun.JRunSoundClosure.SBPe.RbC_logS (P2 := P2) (kJ := kJ) (J := shield3bOutJointGeo)
        (b := A.run G) (G := G) x hx, hlog]
    simp only [List.append_assoc]
  generalize hA0 : (A.runLog G).2 = Al at hLg hAq
  generalize hLL : ((A.bind (RbC2 au tags Cf nL P2 kJ shield3bOutJointGeo)).runLog G).2 = Lg at hLg hP hnp hnc ⊢
  generalize hP2 : ((P2 (A.run G)).runLog G).2 = P2l at hLg hPreK
  generalize hAb : opsToIts (some key) (bindSitesOps x.2.2.1 x.2.1) hb_sites = absIts at hLg htrial htb
  have hAbS : ∀ it ∈ absIts, ∃ ti, it.1.1 = .std (some key) ti
      ∧ ∀ l x', ti = .absorb l x' → l ≠ ascii "joint-classifier-outer-anchor" := by
    intro it hit
    rw [← hAb] at hit
    obtain ⟨ti, h1, h2⟩ := opsToIts_std (some key) _ hb_sites it hit
    exact ⟨ti, h1, fun l x' h => bindSitesOps_lbl _ _ l x' (h2 l x' h)⟩
  have hsq : sqRangeIts (by omega : 48 ≤ L) (some key) x.1.counter 54
      = sqRangeIts (by omega : 48 ≤ L) (some key) x.1.counter 53
        ++ [squeezeIt (by omega : 48 ≤ L) (some key) (x.1.counter + UInt64.ofNat 53)] := by
    simp only [sqRangeIts, List.range_succ, List.map_append, List.map_singleton]
  have hSqS : ∀ it ∈ sqRangeIts (by omega : 48 ≤ L) (some key) x.1.counter 54, ∃ c', it.1.1 = .std (some key) (.squeeze c') :=
    sqRangeIts_std (by omega) (some key) x.1.counter 54
  generalize hSq : sqRangeIts (by omega : 48 ≤ L) (some key) x.1.counter 54 = sqIts at hLg htrial htb hsq hSqS
  generalize hS53 : sqRangeIts (by omega : 48 ≤ L) (some key) x.1.counter 53 = sq53 at hsq
  generalize hItl : squeezeIt (by omega : 48 ≤ L) (some key) (x.1.counter + UInt64.ofNat 53) = itl at hsq
  have hitl : ∃ c', itl.1.1 = .std (some key) (.squeeze c') := hSqS itl (by rw [hsq]; exact List.mem_append_right _ List.mem_cons_self)
  generalize hdA : (chainSeg C G [] x.1.state absIts).2 = dA at hLg htb htrial
  -- the clean region
  have hV : ∀ e ∈ P2l ++ (chainLogSeg C G x.1.state absIts ++ chainLogSeg C G dA sqIts),
      absK (keyBytes (some kJ) ++ ascii "joint-classifier-outer-anchor") e.1 ≠ some trial.state := by
    intro e he habs
    rcases List.mem_append.mp he with h1 | h1
    · exact hPreK e h1 (absK_key kJ _ e.1 _ habs)
    · rcases List.mem_append.mp h1 with h2 | h2
      · obtain ⟨d', it, hit, he1⟩ := chainLogSeg_mem C G absIts x.1.state e h2
        obtain ⟨ti, hti, hl⟩ := hAbS it hit
        rw [he1, absK_link_none C hC_link kJ _ d' it _ ti hti hl] at habs
        cases habs
      · obtain ⟨d', it, hit, he1⟩ := chainLogSeg_mem C G sqIts dA e h2
        obtain ⟨c', hc'⟩ := hSqS it hit
        rw [he1, absK_link_none C hC_link kJ _ d' it _ _ hc' (fun l x' h => by cases h)] at habs
        cases habs
  have hQ : ∀ q ∈ chainSegQs C G x.1.state absIts ++ chainSegQs C G dA sqIts,
      q ∈ (P2l ++ (chainLogSeg C G x.1.state absIts ++ chainLogSeg C G dA sqIts)).map Prod.fst := by
    intro q hq
    rw [List.map_append, List.map_append, chainLogSeg_fst, chainLogSeg_fst]
    exact List.mem_append_right _ hq
  have hQL : ∀ q ∈ chainSegQs C G x.1.state absIts ++ chainSegQs C G dA sqIts, q ∈ Lg.map Prod.fst := by
    intro q hq
    rw [hLg]
    exact List.map_subset _ (List.subset_append_of_subset_left _ (List.subset_append_right _ _)) (hQ q hq)
  have hall : ∀ q ∈ chainSegQs C G x.1.state (absIts ++ sqIts), q ∈ Lg.map Prod.fst := by
    rw [chainSegQs_append, hdA]
    exact hQL
  have hd53 : (chainSeg C G [] x.1.state (absIts ++ sq53)).2 = (chainSeg C G [] dA sq53).2 := by
    rw [chainSeg_append, ← hdA]
    exact chainSeg_snd_acc C G _ _ _ _
  have htr : trial.state = G (C.link (chainSeg C G [] dA sq53).2 itl) := by
    rw [htrial, hsq, chainSeg_snoc]
  have hcut := cut_holds (absK (keyBytes (some kJ) ++ ascii "joint-classifier-outer-anchor")) trial.state Al
    (P2l ++ (chainLogSeg C G x.1.state absIts ++ chainLogSeg C G dA sqIts))
    ([(C.start i0, G (C.start i0))] ++ chainLogSeg C G (G (C.start i0))
      (opsToIts (some kJ) (jointChildOps kJ key shield3bOutJointGeo x.2.1 trial) hb_ch)
      ++ ZK60.Lib.SegmentRun.JRunSoundClosure.SBRb2.extLog au tags Cf nL P2 kJ shield3bOutJointGeo (A.run G) G)
    hV _ hQ (by
      intro j hj e he hab
      rw [← hLg] at he ⊢
      have hjq : j < qa := lt_of_lt_of_le hj hAq
      have hql : C.link (chainSeg C G [] x.1.state (absIts ++ sq53)).2 itl ∈ Lg.map Prod.fst := by
        apply hall
        rw [hsq, ← List.append_assoc, chainSegQs_snoc]
        exact List.mem_append_right _ List.mem_cons_self
      obtain ⟨c', hc'⟩ := hitl
      have habsl : absK (keyBytes (some kJ) ++ ascii "joint-classifier-outer-anchor")
          (C.link (chainSeg C G [] x.1.state (absIts ++ sq53)).2 itl) = none :=
        absK_link_none C hC_link kJ _ _ itl _ _ hc' (fun l x' h => by cases h)
      have hne : e.1 ≠ C.link (chainSeg C G [] x.1.state (absIts ++ sq53)).2 itl := by
        intro h
        rw [h, habsl] at hab
        cases hab
      by_cases hin : C.link (chainSeg C G [] x.1.state (absIts ++ sq53)).2 itl ∈ (Lg.take j).map Prod.fst
      · have hname : ∀ it' ∈ absIts ++ sq53 ++ [itl], ∀ d', d' ∈ digs3 (C.link d' it', G (C.link d' it')) := by
          intro it' hit' d'
          rw [List.append_assoc, ← hsq, List.mem_append] at hit'
          rcases hit' with h | h
          · obtain ⟨ti, hti, _⟩ := hAbS it' h
            exact name_link C hC_link d' it' _ ti hti _
          · obtain ⟨c'', hc''⟩ := hSqS it' h
            exact name_link C hC_link d' it' _ _ hc'' _
        have hall' := segQs_take C G Lg hP qa rt hnp j hjq.le x.1.state (absIts ++ sq53) itl hname
          (by rw [List.append_assoc, ← hsq]; exact hall) hin
        intro q hq
        apply hall'
        rw [List.append_assoc, ← hsq, chainSegQs_append, hdA]
        exact hq
      · exfalso
        exact hnp (predWR'_of_absPre G Lg hP qa rt _ j e he hjq _ (by rw [hd53, ← htr]; exact hab) hne hql hin))
  rw [← hLg] at hcut
  have hnc' : NoCollL (cutAt (absK (keyBytes (some kJ) ++ ascii "joint-classifier-outer-anchor")) trial.state Lg) :=
    noCollL_prefix hnc (List.take_prefix _ _)
  have hP' : ∀ e ∈ cutAt (absK (keyBytes (some kJ) ++ ascii "joint-classifier-outer-anchor")) trial.state Lg,
      e.2 = G e.1 := fun e he => hP e (List.take_subset _ _ he)
  have htb' := htb _ hP' hnc' (fun q hq => hcut q (List.mem_append_left _ hq))
    (fun q hq => hcut q (List.mem_append_right _ hq))
  unfold ancTs
  rw [htb']
  dsimp only [Bind.bind, Option.bind]
  rw [← hws, hcb]
  rfl

/-- **`hR` IN `SBLc.lcfC`'S FORM** at the labelled census terms `tsLCL (A.bind (RbC2 ..)) C s 1` of any extension of
the run's log: for the outer key, at the statement `(hdrC .., 0)`, the reader returns the run's `claimBatch` terms. -/
theorem hR_C (hL384 : 384 ≤ L) (hLJ : (startMsg (ascii jointOpening)).length ≤ L)
    {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (hC_link : ∀ d (it : ItF R_J Ks_J L), (C.link d it).1 = it.1.1.nkey ∧ (C.link d it).2.1 = NIt.nbytes d it.1.1)
    (i0 : ι) (kJ : Dig) (hC_start : C.start i0 = (some kJ, ⟨startMsg (ascii jointOpening), hLJ⟩))
    (au : AuOC L) (tags : Role → MTag) (Cf : JointCfg) (nL : ℕ)
    (P2 : σ × List (List UInt8) → OC (QB L) Dig (Option PreOut2))
    (A : OC (QB L) Dig (σ × List (List UInt8))) (qa : ℕ) (hA : A.Bounded qa)
    (rt : List (QB L × Dig) → Option Dig) (G : QB L → Dig)
    (hnx : ¬ XcZ2 au tags Cf nL P2 kJ shield3bOutJointGeo A qa rt G)
    (hPreK : ∀ e ∈ ((P2 (A.run G)).runLog G).2, e.1.1 ≠ some kJ)
    (x : PreOut2) (hx : (P2 (A.run G)).run G = some x)
    (c : ZK60.J.Census) (heval : projectWide c = some x.2.2.1)
    (trial child : Tr) (ws : List Fp2)
    (hbind : bindJoint (liftH G) kJ shield3bOutJointGeo 54 x.1 x.2.1 x.2.2.1 = some (trial, child, ws))
    (s : Shp) (R : List (QB L × Dig)) {K Qc : Type} [Zero K] :
    ∀ key, x.1.key = some key → ∀ tgt ts,
      claimBatch s.rowVars s.width true [(0, x.2.2.1.map fun c => (c.terms, c.value))] ws = some (tgt, ts) →
        tsLCL (K := K) (Qc := Qc) (A.bind (RbC2 au tags Cf nL P2 kJ shield3bOutJointGeo)) C s 1
          (((A.bind (RbC2 au tags Cf nL P2 kJ shield3bOutJointGeo)).runLog G).2 ++ R)
          (hdrC G kJ key x.2.1 trial, fun _ => 0) = ts := by
  intro key hkey tgt ts hcb
  show (tsRdSL _ C s 1 _ (hdrC G kJ key x.2.1 trial)).getD [] = ts
  rw [tsRdSL_bind hL384 hLJ C hC_link i0 kJ hC_start au tags Cf nL P2 A qa hA rt G hnx hPreK x hx c heval key hkey
    trial child ws hbind s R tgt ts hcb]
  rfl

end Main

/-! ## Non-vacuity -/

/-- A second fixture digest. -/
def sbarDig1 : Dig := List.Vector.replicate 32 1

theorem sbar_ne : zeroDig ≠ sbarDig1 := by decide

/-- **The joint key's anchor label differs from the same text under another key and unkeyed**; failure control: the
joint key itself matches it (the guard's label is inhabited). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Dig × Dig
  premises p := p.1 ≠ p.2
  honestAccepts p :=
    keyBytes (some p.1) ++ ascii "joint-classifier-outer-anchor"
        ≠ keyBytes (some p.2) ++ ascii "joint-classifier-outer-anchor"
      ∧ keyBytes none ++ ascii "joint-classifier-outer-anchor"
        ≠ keyBytes (some p.1) ++ ascii "joint-classifier-outer-anchor"
      ∧ ∃ k, keyBytes k ++ ascii "joint-classifier-outer-anchor"
        = keyBytes (some p.1) ++ ascii "joint-classifier-outer-anchor"

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(zeroDig, sbarDig1), sbar_ne, by
    refine ⟨fun h => sbar_ne (Option.some.inj (keyBytes_app_inj h).1), fun h => ?_, ⟨some zeroDig, rfl⟩⟩
    have h1 := (keyBytes_app_inj h).1
    cases h1⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBAr
