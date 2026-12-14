/-
Profile J v2 (D109), lane J7b, the census data `co` at S: **the census heads' items on every run, and the
verification part's positions (`hposE`) and the listing's queries (`hrep`)** of `SBCz2.J7CenOpZ2`, at the census rule
`WfC (nsCen J.later)` of S's joint geometry, with the listing `repC` read off the unguarded heads `hdBHS`.

* the recording census replay's run cases `RbC2_runN1`, `RbC2_runN2`, **`RbC2_runSS`**, `extLog_N1`, `extLog_N2`,
  `extLog_SS`, `RbC_logS`; **`bindDec`** (an accepted joint bind starts the child transcript fresh and replays the
  child's header absorbs, at the end of its log);
* **`itemsCen`** (a record of the run shape of a prefix of `nsCen` lists, through its heads, exactly its operation items),
  **`cenOps_shR`** (the census operations have that shape on EVERY run), **`hdC_items`**;
* **`repC`** (the listing: the one chain `((), hdBHS ..)` when the bind accepted, none otherwise; design note: a chain
  listed on a run whose bind refused would have its start query unasked, against `hrep`);
* **`coreJ`**: on an accepted bind, the verification's log meets `PosOK` with no counted position and every query of
  the listed chain is logged (`SBFa.fKs_jVerT`, `VPos.jcNewOC_posOK`, `VPos.jOpsOC_posOK`);
* **`hposE_C`**, **`hrep_C`**: the two fields of `J7CenOpZ2` at `rep := fun G => repC .. ((A.bind RbC2).run G)`;
* `auK_leaf`: S's authenticator `auLeaf lrV2OC.oc` asks only outside the joint key, under key separation.

Premises: `2^16 ≤ L < 2^64`, the census offset `off (some kJ) = 0`, the child absorbs fit (`hfitC`, at S
`SBSz.hfitC_S`), the authenticator asks outside the joint key (`SBFa.AuK`, at S `auK_leaf` from `keySepJS`). No
premise carries a conclusion. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SBZc`'s (a two-run step list parses under `WfC [2, 1]`; failure
control: under `WfC [1, 1]` it is not whole-stepped).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBFa
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBGd
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBNs
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RunHd
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWTwS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.KeyTailS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBPe

open ZK60 ZK60.Sound ZK60.Exec ZK60.J ZK60.J.Run
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (ChainEncF Wins chgF chgF_of_ldec_none)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ChgJ (RepAt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VPos (PosOK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunHd (hdsR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TailKs (fKs posOK_filterKs)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KeysQ (AllQ allQ_notKs_role)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (AuOC auLeaf)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwA (ShR sqLs stpOK_sqLs shR_nil shR_append shR_abs)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRb (RbC RbOut)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRb2 (PreOut2 preOf preOf_log preOf_run dropT JRec RbC2 RbC2_log extLog
  jVerT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHdC (cenOps cenOps_some)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBZc (nsCen WfC geoS sumS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBNs (KsC stC stC_inj forestC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSZ (hdBHS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBFa (AuK fKs_jVerT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcNewOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim (jcDrawFieldsOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermReplay (jcOGuard)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJ (sJ)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov (R_J bindJointOC jointChildOps bindSitesOps
  jointOpening_start_noLink)
open ZK60.Lib.SegmentRun.JHonest.OutWire (shield3bOutJointGeo)
open ZK60.HonestShield (KeySep)

/-! ## 1. The recording census replay's run cases and the bind's tail -/

section Run

variable {L : ℕ} {σ : Type} (au : AuOC L) (tags : Role → MTag) (C : JointCfg) (nL : ℕ)
  (P2 : σ × List (List UInt8) → OC (QB L) Dig (Option PreOut2)) (kJ : Dig) (J : JointGeo)
  (b : σ × List (List UInt8)) (G : QB L → Dig)

theorem RbC2_runN1 (hx : (P2 b).run G = none) :
    (RbC2 au tags C nL P2 kJ J b).run G = (b, none, (none, [])) := by
  unfold RbC2
  rw [OC.run_bind, hx]
  rfl

theorem RbC2_runN2 (x : PreOut2) (hx : (P2 b).run G = some x)
    (hz : (bindJointOC (L := L) kJ J 54 x.1 x.2.1 x.2.2.1).run G = none) :
    (RbC2 au tags C nL P2 kJ J b).run G = (b, some (dropT x, none), (none, [])) := by
  unfold RbC2
  rw [OC.run_bind, hx]
  dsimp only
  rw [OC.run_bind, hz]
  rfl

theorem RbC2_runSS (x : PreOut2) (z : Tr × Tr × List Fp2) (hx : (P2 b).run G = some x)
    (hz : (bindJointOC (L := L) kJ J 54 x.1 x.2.1 x.2.2.1).run G = some z) :
    (RbC2 au tags C nL P2 kJ J b).run G
      = (b, some (dropT x, some z), (jVerT au tags C nL J x.2.2.1 z.2.1 z.2.2 x.2.1 x.2.2.2.1 x.2.2.2.2).run G) := by
  unfold RbC2
  rw [OC.run_bind, hx]
  dsimp only
  rw [OC.run_bind, hz]
  dsimp only
  rw [OC.run_bind]
  rfl

theorem extLog_N1 (hx : (P2 b).run G = none) : extLog au tags C nL P2 kJ J b G = [] := by
  unfold extLog
  rw [hx]

theorem extLog_N2 (x : PreOut2) (hx : (P2 b).run G = some x)
    (hz : (bindJointOC (L := L) kJ J 54 x.1 x.2.1 x.2.2.1).run G = none) : extLog au tags C nL P2 kJ J b G = [] := by
  unfold extLog
  rw [hx]
  dsimp only
  rw [hz]

theorem extLog_SS (x : PreOut2) (z : Tr × Tr × List Fp2) (hx : (P2 b).run G = some x)
    (hz : (bindJointOC (L := L) kJ J 54 x.1 x.2.1 x.2.2.1).run G = some z) :
    extLog au tags C nL P2 kJ J b G
      = ((jVerT au tags C nL J x.2.2.1 z.2.1 z.2.2 x.2.1 x.2.2.2.1 x.2.2.2.2).runLog G).2 := by
  unfold extLog
  rw [hx]
  dsimp only
  rw [hz]

theorem RbC_logS (x : PreOut2) (hx : (P2 b).run G = some x) :
    ((RbC (preOf P2) kJ J b).runLog G).2
      = ((P2 b).runLog G).2 ++ ((bindJointOC (L := L) kJ J 54 x.1 x.2.1 x.2.2.1).runLog G).2 := by
  unfold RbC
  rw [OC.runLog_bind, preOf_log, preOf_run, hx]
  change ((P2 b).runLog G).2 ++ (OC.runLog G ((bindJointOC (L := L) kJ J 54 x.1 x.2.1 x.2.2.1).bind
    fun y => OC.ret (b, some (dropT x, y)))).2 = _
  rw [OC.runLog_bind]
  simp only [OC.runLog, List.append_nil]

/-- **THE ACCEPTED JOINT BIND'S TAIL**: the outer key is some `key`; the log ends with the child's fresh start and its
header absorbs, and the child transcript is their replay. -/
theorem bindDec (outer : Tr) (root : Dig) (sites : List SiteJ) (z : Tr × Tr × List Fp2)
    (hz : (bindJointOC (L := L) kJ J 54 outer root sites).run G = some z) :
    ∃ key, outer.key = some key ∧ ∃ pre : List (QB L × Dig),
      ((bindJointOC (L := L) kJ J 54 outer root sites).runLog G).2
        = pre ++ (((jcNewOC (L := L) (ascii jointOpening) (some kJ)).runLog G).2
          ++ ((jOpsOC ((jcNewOC (L := L) (ascii jointOpening) (some kJ)).run G)
            (jointChildOps kJ key J root z.1)).runLog G).2)
      ∧ z.2.1 = (jOpsOC ((jcNewOC (L := L) (ascii jointOpening) (some kJ)).run G)
            (jointChildOps kJ key J root z.1)).run G := by
  unfold bindJointOC jcOGuard at hz ⊢
  by_cases h1 : (54 = 54 ∧ sites.length = 54 ∧ ∀ c ∈ sites, c.terms.length ≤ 3)
  swap
  · rw [ite_eq_right h1] at hz
    cases hz
  rw [ite_eq_left h1] at hz ⊢
  cases hk : outer.key with
  | none =>
    rw [hk] at hz
    cases hz
  | some key =>
    rw [hk] at hz
    try dsimp only at hz
    try dsimp only
    by_cases h2 : sites.length = 54
    swap
    · rw [ite_eq_right h2] at hz
      cases hz
    rw [ite_eq_left h2] at hz ⊢
    split_ifs at hz ⊢ with h3
    swap
    · cases hz
    refine ⟨key, rfl, ?_⟩
    rw [OC.run_bind] at hz
    rw [OC.runLog_bind]
    generalize (jOpsOC outer (bindSitesOps sites root)).run G = t1 at hz ⊢
    rw [OC.run_bind] at hz
    rw [OC.runLog_bind]
    generalize (jcDrawFieldsOC (L := L) t1 sites.length true).run G = r at hz ⊢
    rcases r with _ | ⟨ws, t2⟩
    · cases hz
    · try dsimp only at hz
      try dsimp only
      rw [OC.run_bind, OC.run_bind] at hz
      rw [OC.runLog_bind, OC.runLog_bind]
      obtain rfl := Option.some.inj hz
      refine ⟨((jOpsOC outer (bindSitesOps sites root)).runLog G).2 ++
        ((jcDrawFieldsOC (L := L) t1 sites.length true).runLog G).2, ?_, rfl⟩
      simp only [OC.runLog, List.append_nil, List.append_assoc]

end Run

/-! ## 2. The census heads' items on every run -/

section Items

variable {L : ℕ} (kJ : Dig) (off : Option Dig → UInt64)
  (hW : ∀ k, 0 < WfC (nsCen shield3bOutJointGeo.later) k)
  (hW64 : ∀ k, WfC (nsCen shield3bOutJointGeo.later) k ≤ 2 ^ 64)

/-- **A record of the run shape of a prefix of the census runs lists, through its heads, exactly its items.** -/
theorem itemsCen (hL64 : L < 2 ^ 64) (hoff : off (some kJ) = 0) (ops : List Op)
    (hsh : ∃ r, r <+: nsCen shield3bOutJointGeo.later ∧ ShR L r ops) :
    ((hdsR R_J (KsC kJ) L off (WfC (nsCen shield3bOutJointGeo.later)) (some kJ) rfl ops).flatMap
        (stepsF R_J (KsC kJ) L off (WfC (nsCen shield3bOutJointGeo.later)) hW hW64).items).map (fun y => y.1.1)
      = (opItems 0 ops).map (NIt.std (some kJ)) := by
  obtain ⟨r, hr, hlen, hpos, Z, hZ, hs⟩ := hsh
  refine RunHd.hdsR_items R_J (KsC kJ) L off _ hW hW64 (some kJ) rfl ops ⟨Z, hZ, ?_⟩ (fun t ht => ?_)
  · have e : (fun c => WfC (nsCen shield3bOutJointGeo.later) (c + off (some kJ)))
        = WfC (nsCen shield3bOutJointGeo.later) := funext fun c => by
      rw [hoff, show (0 : UInt64) = UInt64.ofNat 0 from rfl, Link.u64_add_ofNat_zero]
    rw [e]
    obtain ⟨tl, htl⟩ := hr
    have hsum : (sqLs Z).sum ≤ (nsCen shield3bOutJointGeo.later).sum := by
      rw [← htl, hs, List.sum_append]
      omega
    have h := stpOK_sqLs (WfC (nsCen shield3bOutJointGeo.later)) Z 0 0 (nsCen shield3bOutJointGeo.later)
      (by rw [hs]; exact ⟨tl, htl⟩)
      (by rw [hs]; exact hpos) (fun i hi => by
        unfold WfC
        have := sumS
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])
    exact h
  · have hfit := opItems_fit L hL64 0 ops hlen t ht
    exact ⟨hfit.1, hfit.2, SBGd.noRkJ t⟩

/-- **THE CENSUS OPERATIONS HAVE THE RUN SHAPE OF A PREFIX OF `nsCen` ON EVERY RUN** of the recording census replay. -/
theorem cenOps_shR (hL : 65536 ≤ L)
    (hfitC : ∀ (key root : Dig) (t : Tr), ∀ op ∈ jointChildOps kJ key shield3bOutJointGeo root t,
      ∃ l x, op = Op.absorb l x ∧ 48 + l.length + x.length ≤ L)
    {σ : Type} (au : AuOC L) (tags : Role → MTag) (C : JointCfg) (nL : ℕ)
    (P2 : σ × List (List UInt8) → OC (QB L) Dig (Option PreOut2)) (b : σ × List (List UInt8)) (G : QB L → Dig) :
    ∃ r, r <+: nsCen shield3bOutJointGeo.later
      ∧ ShR L r (cenOps kJ shield3bOutJointGeo ((RbC2 au tags C nL P2 kJ shield3bOutJointGeo b).run G)) := by
  have h0 : ∃ r, r <+: nsCen shield3bOutJointGeo.later ∧ ShR L r [] := ⟨[], List.nil_prefix, shR_nil L⟩
  cases hx : (P2 b).run G with
  | none =>
    rw [RbC2_runN1 au tags C nL P2 kJ shield3bOutJointGeo b G hx]
    exact h0
  | some x =>
    cases hz : (bindJointOC (L := L) kJ shield3bOutJointGeo 54 x.1 x.2.1 x.2.2.1).run G with
    | none =>
      rw [RbC2_runN2 au tags C nL P2 kJ shield3bOutJointGeo b G x hx hz]
      exact h0
    | some z =>
      rw [RbC2_runSS au tags C nL P2 kJ shield3bOutJointGeo b G x z hx hz]
      cases hk : (dropT x).1.key with
      | none =>
        have e : cenOps kJ shield3bOutJointGeo (b, some (dropT x, some z),
            (jVerT au tags C nL shield3bOutJointGeo x.2.2.1 z.2.1 z.2.2 x.2.1 x.2.2.2.1 x.2.2.2.2).run G) = [] := by
          unfold cenOps
          dsimp only
          rw [hk]
        rw [e]
        exact h0
      | some key =>
        rw [cenOps_some kJ shield3bOutJointGeo b (dropT x) z _ key hk]
        have latS : SWTwB.LatOK shield3bOutJointGeo.later := by
          unfold SWTwB.LatOK
          decide
        obtain ⟨r, hr, hsh⟩ := (SBOk.okR_jVerT L hL au tags C nL shield3bOutJointGeo latS x.2.2.1 z.2.1 z.2.2
          x.2.1 x.2.2.2.1 x.2.2.2.2 geoS.1 G).2
        have hc : ShR L [] (jointChildOps kJ key shield3bOutJointGeo (dropT x).2.1 z.1) :=
          shR_abs L _ (fun op hop => by
            obtain ⟨l, x', e, -⟩ := hfitC key _ _ op hop
            exact ⟨l, x', e⟩) (fun op hop => by
            obtain ⟨l, x', rfl, h⟩ := hfitC key _ _ op hop
            exact h)
        exact ⟨r, hr, shR_append L hc hsh⟩

/-- **THE CENSUS HEADS' ITEMS ON EVERY RUN** are the census operations' items under the joint key. -/
theorem hdC_items (hL : 65536 ≤ L) (hL64 : L < 2 ^ 64) (hoff : off (some kJ) = 0)
    (hfitC : ∀ (key root : Dig) (t : Tr), ∀ op ∈ jointChildOps kJ key shield3bOutJointGeo root t,
      ∃ l x, op = Op.absorb l x ∧ 48 + l.length + x.length ≤ L)
    {σ : Type} (au : AuOC L) (tags : Role → MTag) (C : JointCfg) (nL : ℕ)
    (P2 : σ × List (List UInt8) → OC (QB L) Dig (Option PreOut2)) (b : σ × List (List UInt8)) (G : QB L → Dig) :
    ((hdBHS R_J (KsC kJ) L (WfC (nsCen shield3bOutJointGeo.later)) off (some kJ) rfl (cenOps kJ shield3bOutJointGeo)
        ((RbC2 au tags C nL P2 kJ shield3bOutJointGeo b).run G)).flatMap
        (stepsF R_J (KsC kJ) L off (WfC (nsCen shield3bOutJointGeo.later)) hW hW64).items).map (fun y => y.1.1)
      = (opItems 0 (cenOps kJ shield3bOutJointGeo ((RbC2 au tags C nL P2 kJ shield3bOutJointGeo b).run G))).map
          (NIt.std (some kJ)) :=
  itemsCen kJ off hW hW64 hL64 hoff _ (cenOps_shR kJ hL hfitC au tags C nL P2 b G)

/-- **THE CENSUS LISTING**: the unguarded heads' chain when the bind accepted, none otherwise. -/
noncomputable def repC {σ : Type} (o : σ × RbOut × JRec) : List (Unit × List (ItF R_J (KsC kJ) L)) :=
  match o.2.1 with
  | some (_, some _) =>
    [((), hdBHS R_J (KsC kJ) L (WfC (nsCen shield3bOutJointGeo.later)) off (some kJ) rfl
      (cenOps kJ shield3bOutJointGeo) o)]
  | _ => []

end Items

/-! ## 3. The verification part's positions and the listing's queries -/

section Core

variable {L : ℕ} (kJ : Dig) (hLJ : (startMsg (ascii jointOpening)).length ≤ L) (off : Option Dig → UInt64)
  (hW : ∀ k, 0 < WfC (nsCen shield3bOutJointGeo.later) k)
  (hW64 : ∀ k, WfC (nsCen shield3bOutJointGeo.later) k ≤ 2 ^ 64)

/-- **THE CORE**: on an accepted bind, the recording joint verification's log meets `PosOK` (no counted position)
after any prefix ending with the census replay's log, and every query of the listed chain is logged. -/
theorem coreJ (hL : 65536 ≤ L) (hL64 : L < 2 ^ 64) (hoff : off (some kJ) = 0)
    (hfitC : ∀ (key root : Dig) (t : Tr), ∀ op ∈ jointChildOps kJ key shield3bOutJointGeo root t,
      ∃ l x, op = Op.absorb l x ∧ 48 + l.length + x.length ≤ L)
    {σ : Type} (au : AuOC L) (tags : Role → MTag) (hau : AuK (KsC kJ) au tags) (C : JointCfg) (nL : ℕ)
    (P2 : σ × List (List UInt8) → OC (QB L) Dig (Option PreOut2)) (b : σ × List (List UInt8)) (G : QB L → Dig)
    (x : PreOut2) (z : Tr × Tr × List Fp2) (hx : (P2 b).run G = some x)
    (hz : (bindJointOC (L := L) kJ shield3bOutJointGeo 54 x.1 x.2.1 x.2.2.1).run G = some z)
    (Pa : List (QB L × Dig)) :
    PosOK (forestC kJ hLJ) (stepsF R_J (KsC kJ) L off (WfC (nsCen shield3bOutJointGeo.later)) hW hW64) G
        (repC kJ off ((RbC2 au tags C nL P2 kJ shield3bOutJointGeo b).run G)) ∅
        (Pa ++ ((RbC (preOf P2) kJ shield3bOutJointGeo b).runLog G).2)
        ((jVerT au tags C nL shield3bOutJointGeo x.2.2.1 z.2.1 z.2.2 x.2.1 x.2.2.2.1 x.2.2.2.2).runLog G).2
      ∧ ∀ q ∈ repC kJ off ((RbC2 au tags C nL P2 kJ shield3bOutJointGeo b).run G),
        ∀ y ∈ OC.queries G (((forestC kJ hLJ).toEnc q.1).chainOC
          (q.2.flatMap (stepsF R_J (KsC kJ) L off (WfC (nsCen shield3bOutJointGeo.later)) hW hW64).items)),
        y ∈ ((Pa ++ ((RbC (preOf P2) kJ shield3bOutJointGeo b).runLog G).2)
          ++ ((jVerT au tags C nL shield3bOutJointGeo x.2.2.1 z.2.1 z.2.2 x.2.1 x.2.2.2.1 x.2.2.2.2).runLog G).2).map
            Prod.fst := by
  obtain ⟨key, hkey, pre, hlogB, hch⟩ := bindDec kJ shield3bOutJointGeo G x.1 x.2.1 x.2.2.1 z hz
  have ho := RbC2_runSS au tags C nL P2 kJ shield3bOutJointGeo b G x z hx hz
  generalize hv : (jVerT au tags C nL shield3bOutJointGeo x.2.2.1 z.2.1 z.2.2 x.2.1 x.2.2.2.1 x.2.2.2.2) = V at ho ⊢
  have hcen : cenOps kJ shield3bOutJointGeo ((RbC2 au tags C nL P2 kJ shield3bOutJointGeo b).run G)
      = jointChildOps kJ key shield3bOutJointGeo x.2.1 z.1 ++ (V.run G).2 := by
    rw [ho]
    exact cenOps_some kJ shield3bOutJointGeo b (dropT x) z _ key hkey
  have hitems := hdC_items kJ off hW hW64 hL hL64 hoff hfitC au tags C nL P2 b G
  rw [hcen] at hitems
  generalize hhd : hdBHS R_J (KsC kJ) L (WfC (nsCen shield3bOutJointGeo.later)) off (some kJ) rfl
    (cenOps kJ shield3bOutJointGeo) ((RbC2 au tags C nL P2 kJ shield3bOutJointGeo b).run G) = hds at hitems
  have hrep : repC kJ off ((RbC2 au tags C nL P2 kJ shield3bOutJointGeo b).run G) = [((), hds)] := by
    rw [← hhd]
    unfold repC
    rw [ho]
  rw [hrep]
  have hc : ((), hds) ∈ [((), hds)] := List.mem_singleton_self _
  generalize hS : stepsF R_J (KsC kJ) L off (WfC (nsCen shield3bOutJointGeo.later)) hW hW64 = S at hitems ⊢
  rw [RbC_logS P2 kJ shield3bOutJointGeo b G x hx, hlogB]
  generalize hch0 : (jcNewOC (L := L) (ascii jointOpening) (some kJ)).run G = ch0 at hch ⊢
  have hn := VPos.jcNewOC_posOK (st := stC kJ hLJ) (hinj := stC_inj kJ hLJ)
    (hst := fun _ => jointOpening_start_noLink) S G [((), hds)] () hds (ascii jointOpening) (some kJ) hLJ rfl
    (Pa ++ (((P2 b).runLog G).2 ++ pre))
  rw [hch0] at hn
  obtain ⟨-, n2, n3, n4, n5⟩ := hn
  have hpfx0 : (opItems ch0.counter (jointChildOps kJ key shield3bOutJointGeo x.2.1 z.1)).map (NIt.std (some kJ))
      <+: ((hds.flatMap S.items).drop 0).map (fun y => y.1.1) := by
    rw [n3, List.drop_zero, hitems, opItems_append, List.map_append]
    exact List.prefix_append _ _
  obtain ⟨-, k1, s1, q1⟩ := VPos.jOpsOC_posOK (st := stC kJ hLJ) (hinj := stC_inj kJ hLJ)
    (hst := fun _ => jointOpening_start_noLink) S G [((), hds)] () hds hc (some kJ)
    (jointChildOps kJ key shield3bOutJointGeo x.2.1 z.1) ch0 0
    ((Pa ++ (((P2 b).runLog G).2 ++ pre)) ++ ((jcNewOC (L := L) (ascii jointOpening) (some kJ)).runLog G).2)
    n2 n4 hpfx0 n5
  rw [← hch] at k1 s1
  have hK : KsC kJ z.2.1.key := k1
  have hfa := fKs_jVerT (KsC kJ) G au tags hau C nL shield3bOutJointGeo x.2.2.1 z.2.1 hK z.2.2 x.2.1 x.2.2.2.1
    x.2.2.2.2
  rw [hv] at hfa
  have hctr : z.2.1.counter = opsCtr 0 (jointChildOps kJ key shield3bOutJointGeo x.2.1 z.1) := by
    rw [hch, jOpsOC_run, runOps_counter, n3]
  have hm : (opItems 0 (jointChildOps kJ key shield3bOutJointGeo x.2.1 z.1)).length
      = 0 + (jointChildOps kJ key shield3bOutJointGeo x.2.1 z.1).length := by
    rw [opItems_length, Nat.zero_add]
  have hpfx : (opItems z.2.1.counter (V.run G).2).map (NIt.std (some kJ))
      <+: ((hds.flatMap S.items).drop (0 + (jointChildOps kJ key shield3bOutJointGeo x.2.1 z.1).length)).map
        (fun y => y.1.1) := by
    rw [List.map_drop, hitems, opItems_append, List.map_append, ← hm, hctr]
    rw [← List.length_map (f := NIt.std (some kJ)), List.drop_left]
  have hpre : ∀ y ∈ OC.queries G (((forestC kJ hLJ).toEnc ()).chainOC ((hds.flatMap S.items).take
      (0 + (jointChildOps kJ key shield3bOutJointGeo x.2.1 z.1).length))),
      y ∈ (Pa ++ (((P2 b).runLog G).2 ++ (pre ++ (((jcNewOC (L := L) (ascii jointOpening) (some kJ)).runLog G).2
        ++ ((jOpsOC ch0 (jointChildOps kJ key shield3bOutJointGeo x.2.1 z.1)).runLog G).2)))).map Prod.fst := by
    intro y hy
    have h := q1 y hy
    simpa only [List.append_assoc] using h
  obtain ⟨p1, -, -, q2⟩ := VPos.jOpsOC_posOK (st := stC kJ hLJ) (hinj := stC_inj kJ hLJ)
    (hst := fun _ => jointOpening_start_noLink) S G [((), hds)] () hds hc (some kJ) (V.run G).2 z.2.1
    (0 + (jointChildOps kJ key shield3bOutJointGeo x.2.1 z.1).length) _ k1 s1 hpfx hpre
  refine ⟨posOK_filterKs (KsC kJ) S G _ _ _ (by rw [hfa]; exact p1), fun q hq y hy => ?_⟩
  rw [List.mem_singleton] at hq
  subst hq
  have hlen : (hds.flatMap S.items).length
      ≤ 0 + (jointChildOps kJ key shield3bOutJointGeo x.2.1 z.1).length + (V.run G).2.length := by
    have := congrArg List.length hitems
    rw [List.length_map, List.length_map, opItems_length, List.length_append] at this
    omega
  have h := q2 y (by rw [List.take_of_length_le hlen]; exact hy)
  rw [← hfa] at h
  rw [List.map_append, List.mem_append] at h ⊢
  rcases h with h | h
  · exact Or.inl h
  · refine Or.inr ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    exact List.mem_map.mpr ⟨e, List.mem_of_mem_filter he, rfl⟩

/-- **`J7CenOpZ2.hposE` at the census listing `repC`.** -/
theorem hposE_C (hL : 65536 ≤ L) (hL64 : L < 2 ^ 64) (hoff : off (some kJ) = 0)
    (hfitC : ∀ (key root : Dig) (t : Tr), ∀ op ∈ jointChildOps kJ key shield3bOutJointGeo root t,
      ∃ l x, op = Op.absorb l x ∧ 48 + l.length + x.length ≤ L)
    {σ : Type} (au : AuOC L) (tags : Role → MTag) (hau : AuK (KsC kJ) au tags) (C : JointCfg) (nL : ℕ)
    (P2 : σ × List (List UInt8) → OC (QB L) Dig (Option PreOut2)) (A : OC (QB L) Dig (σ × List (List UInt8)))
    {W α : Type} [Fintype W] (Wd : Wins W Unit (ItF R_J (KsC kJ) L) (QB L) Dig α) (ℓ : ℕ) :
    ∀ G t e, (extLog au tags C nL P2 kJ shield3bOutJointGeo (A.run G) G)[t]? = some e →
      chgF (forestC kJ hLJ) Wd ℓ ((A.runLog G).2 ++ (((RbC (preOf P2) kJ shield3bOutJointGeo (A.run G)).runLog G).2
          ++ (extLog au tags C nL P2 kJ shield3bOutJointGeo (A.run G) G).take t)) e.1 = 0
        ∨ RepAt (forestC kJ hLJ) (stepsF R_J (KsC kJ) L off (WfC (nsCen shield3bOutJointGeo.later)) hW hW64) G
          (repC kJ off ((A.bind (RbC2 au tags C nL P2 kJ shield3bOutJointGeo)).run G))
          ((A.runLog G).2 ++ (((RbC (preOf P2) kJ shield3bOutJointGeo (A.run G)).runLog G).2
            ++ (extLog au tags C nL P2 kJ shield3bOutJointGeo (A.run G) G).take t)) e.1 := by
  intro G t e he
  rw [OC.run_bind]
  cases hx : (P2 (A.run G)).run G with
  | none =>
    rw [extLog_N1 au tags C nL P2 kJ shield3bOutJointGeo _ G hx] at he
    simp at he
  | some x =>
    cases hz : (bindJointOC (L := L) kJ shield3bOutJointGeo 54 x.1 x.2.1 x.2.2.1).run G with
    | none =>
      rw [extLog_N2 au tags C nL P2 kJ shield3bOutJointGeo _ G x hx hz] at he
      simp at he
    | some z =>
      rw [extLog_SS au tags C nL P2 kJ shield3bOutJointGeo _ G x z hx hz] at he ⊢
      obtain ⟨hP, -⟩ := coreJ kJ hLJ off hW hW64 hL hL64 hoff hfitC au tags hau C nL P2 (A.run G) G x z hx hz
        (A.runLog G).2
      rw [← List.append_assoc]
      rcases hP t e he with h | h | h
      · exact Or.inl (chgF_of_ldec_none _ Wd ℓ h)
      · simp at h
      · exact Or.inr h

/-- **`J7CenOpZ2.hrep` at the census listing `repC`.** -/
theorem hrep_C (hL : 65536 ≤ L) (hL64 : L < 2 ^ 64) (hoff : off (some kJ) = 0)
    (hfitC : ∀ (key root : Dig) (t : Tr), ∀ op ∈ jointChildOps kJ key shield3bOutJointGeo root t,
      ∃ l x, op = Op.absorb l x ∧ 48 + l.length + x.length ≤ L)
    {σ : Type} (au : AuOC L) (tags : Role → MTag) (hau : AuK (KsC kJ) au tags) (C : JointCfg) (nL : ℕ)
    (P2 : σ × List (List UInt8) → OC (QB L) Dig (Option PreOut2)) (A : OC (QB L) Dig (σ × List (List UInt8))) :
    ∀ G, ∀ q ∈ repC kJ off ((A.bind (RbC2 au tags C nL P2 kJ shield3bOutJointGeo)).run G),
      ∀ y ∈ OC.queries G (((forestC kJ hLJ).toEnc q.1).chainOC
        (q.2.flatMap (stepsF R_J (KsC kJ) L off (WfC (nsCen shield3bOutJointGeo.later)) hW hW64).items)),
      y ∈ ((A.runLog G).2 ++ ((RbC2 au tags C nL P2 kJ shield3bOutJointGeo (A.run G)).runLog G).2).map Prod.fst := by
  intro G q hq y hy
  rw [OC.run_bind] at hq
  rw [RbC2_log, ← List.append_assoc]
  cases hx : (P2 (A.run G)).run G with
  | none =>
    rw [RbC2_runN1 au tags C nL P2 kJ shield3bOutJointGeo _ G hx] at hq
    cases hq
  | some x =>
    cases hz : (bindJointOC (L := L) kJ shield3bOutJointGeo 54 x.1 x.2.1 x.2.2.1).run G with
    | none =>
      rw [RbC2_runN2 au tags C nL P2 kJ shield3bOutJointGeo _ G x hx hz] at hq
      cases hq
    | some z =>
      rw [extLog_SS au tags C nL P2 kJ shield3bOutJointGeo _ G x z hx hz]
      exact (coreJ kJ hLJ off hW hW64 hL hL64 hoff hfitC au tags hau C nL P2 (A.run G) G x z hx hz
        (A.runLog G).2).2 q hq y hy

end Core

/-! ## 4. S's authenticator asks outside the joint key -/

section AtS

/-- **S's authenticator `auLeaf lrV2OC.oc` asks only outside the joint key**, under key separation of the tags
from it (at S `NoTrJk.keySepJS`). -/
theorem auK_leaf {L : ℕ} (kJ : Dig) (tags : Role → MTag) (hsep : ∀ r, KeySep (tags r) (some kJ)) :
    AuK (KsC kJ) (auLeaf (ZK60.Lib.SegmentRun.JPrivacy.QLTree.lrV2OC (L := L)).oc) tags :=
  fun s root pos c => allQ_notKs_role (fun r k hk => by
      have e : k = some kJ := hk
      rw [e]
      exact hsep r)
    (KeyTailS.auLeaf_keysQ _ (fun tag s b => KeyDecS.lrV2OC_keysQ tag s b) tags s root pos c)

end AtS

/-! ## Non-vacuity -/

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SBZc.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SBZc.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBPe
