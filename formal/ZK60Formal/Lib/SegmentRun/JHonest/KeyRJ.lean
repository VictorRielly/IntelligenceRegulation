/-
Item 5 of the J8 lane record (FINDING 10 ruling (a)), transcript keys at any leaf rule: **every leaf-rule verifier
step the corrected producer runs keeps the transcript key** (the twins of `RunReadyInv`'s key lemmas). They are the
key-preservation inputs of the boundary invariant `StateReady` along `LeafRuleRunC.shieldPlanRC lr P` (the step
invariant `RefusalFrameRJ.StepInv`).

* `pcsVerifyR_key`, `pcsAtR_key`, `pcsFieldR_key`: the leaf-rule PCS opening check;
* `maskVerifyR_key`, `maskFieldR_key`: the leaf-rule mask opening check;
* `towerStepR_key`: the leaf-rule block tower step (through `bindBlock`, leaf-independent);
* `jointVerifyXR_key`: the leaf-rule joint attachment check (through `bindJoint`, leaf-independent).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): an empty squeeze schedule keeps a keyed transcript's key
(`challengeFp2Vec_key` at `0`); failure control: a keyed and an unkeyed transcript have different keys.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.RunReadyInv
import ZK60Formal.Lib.SegmentRun.JPrivacy.LeafRuleExec

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.KeyRJ

open ZK60 ZK60.Exec ZK60.J
open ZK60.Lib.SegmentRun.JHonest.RunReadyInv (challengeFp2Vec_key challengeIndices_key zkRhosAux_key absorbVecs_key
  bindBlock_key bindJoint_key)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule pcsVerifyR pcsAtR pcsFieldR w16r2OpenCheckR maskVerifyR
  maskFieldR w16r2MCheckR towerStepR towerVerifyR jointVerifyXR jointVerifyR)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

variable (lr : LeafRule) (H : HIn → Dig)

/-- **The leaf-rule PCS check keeps the key.** -/
theorem pcsVerifyR_key (tag : MTag) (prm : PcsPrm) (pt : ℕ → Fp) (ev : Fp → List (List Fp2) → List Fp2)
    (root : Dig) (rows cmLogCols : ℕ) (claims : List ZClaim) (op : OpeningZk) (t t' : Tr)
    (h : pcsVerifyR lr H tag prm pt ev root rows cmLogCols claims op t = .ok t') : t'.key = t.key := by
  unfold pcsVerifyR at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i idx t3 hidx
  split at h
  · cases h
  split at h
  · cases h
  have ht : t3 = t' := Except.ok.inj h
  subst ht
  have h1 := challengeIndices_key H _ t3 prm.nQ prm.nn idx hidx
  exact h1.trans ((absorbVecs_key H _ _).trans (zkRhosAux_key H rows _ t))

/-- **The leaf-rule stage PCS check keeps the key.** -/
theorem pcsAtR_key (tag : MTag) (logN lr' q : ℕ) (root : Dig) (rows : ℕ) (cl : List Block.ZClaim)
    (o : Block.OpeningZk) (t t' : Tr) (h : pcsAtR lr tag logN lr' q H root rows cl o t = .ok t') : t'.key = t.key := by
  unfold pcsAtR at h
  cases hp : pcsVerifyR lr H tag ⟨logN, 2 ^ lr', q, q⟩ (cosetPt (rootFp (logN + lr')))
      (colEncLag (rootFp logN) (2 ^ logN) q) root rows logN (cl.map toZClaim) (toOZ o) t with
  | error e => simp [mapErr, hp] at h
  | ok tr =>
    have he : tr = t' := by simpa [mapErr, hp] using h
    subst he
    exact pcsVerifyR_key lr H tag _ _ _ root rows logN _ _ t tr hp

/-- **The leaf-rule block PCS field check keeps the key.** -/
theorem pcsFieldR_key (tag : MTag) (rowsOf : Block.Cm → ℕ) (cm : Block.Cm) (root : Dig) (cl : List Block.ZClaim)
    (o : Block.OpeningZk) (t t' : Tr) (h : pcsFieldR lr tag rowsOf H cm root cl o t = .ok t') : t'.key = t.key := by
  unfold pcsFieldR w16r2OpenCheckR at h
  cases hp : pcsVerifyR lr H tag w16r2Prm (cosetPt (rootFp 15)) (colEncLag (rootFp 14) (2 ^ 14) 280) root (rowsOf cm)
      14 (cl.map toZClaim) (toOZ o) t with
  | error e => rw [hp] at h; simp [mapErr] at h
  | ok tr =>
    rw [hp] at h
    have he : tr = t' := by simpa [mapErr] using h
    subst he
    exact pcsVerifyR_key lr H tag _ _ _ root (rowsOf cm) 14 _ _ t tr hp

/-- **The leaf-rule mask check keeps the key.** -/
theorem maskVerifyR_key (tag : MTag) (ω512 ω4096 : Fp) (root : Dig) (S : ℕ) (fs : List MaskFunctional)
    (op : MaskOpening) (t t' : Tr) (h : maskVerifyR lr H tag ω512 ω4096 root S fs op t = .ok t') :
    t'.key = t.key := by
  unfold maskVerifyR at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i idx t5 hidx
  split at h
  · cases h
  split at h
  · cases h
  have ht : t5 = t' := Except.ok.inj h
  subst ht
  have h1 := challengeIndices_key H _ t5 mQ mDom idx hidx
  exact h1.trans (challengeFp2Vec_key H (2 * S + 2) _)

/-- **The leaf-rule block mask field check keeps the key.** -/
theorem maskFieldR_key (tag : MTag) (S : ℕ) (root : Dig) (fs : List Block.MaskFunctional) (mo : Block.MaskOpening)
    (t t' : Tr) (h : maskFieldR lr tag S H root fs mo t = .ok t') : t'.key = t.key := by
  unfold maskFieldR w16r2MCheckR at h
  cases hm : maskVerifyR lr H tag (rootFp 9) (rootFp 12) root S (fs.map toMF) (toMO mo) t with
  | error e => simp [mapErr, hm] at h
  | ok tr =>
    have he : tr = t' := by simpa [mapErr, hm] using h
    subst he
    exact maskVerifyR_key lr H tag _ _ root S _ _ t tr hm

/-- **The leaf-rule block tower step keeps the key.** -/
theorem towerStepR_key {SrcC FP : Type} (J : ZK60.J.Blk.JParams SrcC FP) (aRoot hRoot : Dig)
    (ac hc : List Block.ZClaim) (bytes : List UInt8) (t t' : Tr)
    (h : towerStepR lr H J aRoot hRoot ac hc bytes t = some t') : t'.key = t.key := by
  unfold towerStepR at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨hs, bal⟩, _, _, _, sc, _, htv⟩ := h
  unfold towerVerifyR at htv
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at htv
  obtain ⟨⟨first, tail⟩, _, ⟨outer, anchor, ws⟩, hb, _, _, _, _, he⟩ := htv
  simp only [Pure.pure, Option.some.injEq] at he
  rw [← he]
  exact bindBlock_key H J.cfg.kOpen t outer aRoot hRoot _ _ J.cfg.allowZero anchor ws hb

/-- **The leaf-rule joint attachment check keeps the key.** -/
theorem jointVerifyXR_key (tags : ZK60.B6b.TowerExec.Role → MTag) (C : ZK60.B6b.TowerExec.JointCfg)
    (t t' : Tr) (root : Dig) (claims : List ZK60.B6b.TowerExec.SiteJ) (bytes : List UInt8)
    (h : jointVerifyXR lr H tags C t root claims bytes = some t') : t'.key = t.key := by
  unfold jointVerifyXR jointVerifyR at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨first, tail⟩, _, ⟨parent, child, ws⟩, hb, _, _, _, _, he⟩ := h
  simp only [Pure.pure, Option.some.injEq] at he
  rw [← he]
  exact bindJoint_key H C.kJoint C.geo C.evalSites t parent child root claims ws hb

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a keyed transcript; an empty squeeze schedule keeps its key. Failure control: the unkeyed
transcript has a different key. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Tr
  premises t := t = ⟨zeroDig, 0, some zeroDig⟩
  honestAccepts t := (∀ H : HIn → Dig, (t.challengeFp2Vec H 0).2.key = t.key) ∧
    t.key ≠ (⟨zeroDig, 0, none⟩ : Tr).key

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨⟨zeroDig, 0, some zeroDig⟩, rfl, fun H => challengeFp2Vec_key H 0 _, by simp⟩

end ZK60.Lib.SegmentRun.JHonest.KeyRJ
