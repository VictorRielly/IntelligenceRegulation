/-
Profile J v2 (D109), D105's own-query route (3), step (b') for OUT-C (the coordinator's ruling on the reduction lane's
FINDING 28, correction 28a): **the per-piece accounts of a block of the recording pass** on the multi-block account
`PosCh.PosC`, ready for the guarded OUT-C twin.

A block of S's recording pass (`TwTerm.blkOCJT`) asks, from a transcript at position `m` of the global operation
sequence `W`: its stage absorbs, the source part (re-asking a prefix of the frame's operations), the frame's operations,
the terminal part (the bind re-asking a prefix of the tower operations, then the anchor, the plan digest, the first
rung and the later chain, all keyed outside the run key) and the tower operations. Here each piece is a triple with NO
counted position:

* twin triples `TrpW` (a `PosCh.TrpC` on the twin's value), `trpW_wRet`, `trpW_wLift`, `trpW_wBind`, `trpW_wOBind`,
  `trpW_mono`; `trpC_ne` (a computation asking only outside the run key keeps the position);
* `preW_key`, **`opsN_trpW`** (the stage absorbs, the frame's and the tower's operations: `jcOpsN n` of operations within
  the cap that begin the rest of `W`), **`src_trpW`** (the source part `SrcSkip.jcSrcOCs`, by its log
  `jcSrcOCs_log`), **`bind_trpC`** (the bind, `TermPos.jcBindBlockOC_eq`: a re-ask of the four absorbs and the draws,
  then the anchor under `some K_open`), **`term_trpW`** (the whole terminal part `jcTermOCHT`, over the cap or not,
  from the keys of `KeyTailS`);
* at S (`auLeaf lrV2OC.oc`, `firstOCTA lrV2OC (cfg.pubAt s)`, the block configuration `jCfgV2` at `sJ`): **`termS_trpW`**.

Named premises: `hW` (the items of `W` begin the realized items), the prefix facts `hops` / `hbo` (the next operations of
`W`), all facts the guarded twin's output will give by construction. None carries a conclusion. No probability bound; the
constant is untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the stage absorbs of block `0` from the fresh transcript, at the zero
oracle and `W` the absorbs themselves, meet the triple with no counted position (`opsN_trpW` after `jcNewOC_trpC`);
failure control: with the operations NOT a prefix of the rest of `W` the premise fails (`fx_pfx_fail`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.PosCh
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.KeyTailS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.PosBlkS

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.B6b.TowerExec ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcNewOC jcOpsN)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (AuOC auLeaf)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm (FirstOCT jcTermOCHT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosCh (OkE PosC TrpC trpC_ret trpC_mono trpC_bind preW AtW atW_mono
  jOpsOC_trpC' reask_trpC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KeyTailS (HT OQ TwK KL tailT termTowerT_eq ht_tailT contextT_keys
  jcNewOC_kl ldec_none_of_ne)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcSkip (RepP repP_ops repP_bind jcSrcOCs jcSrcOCs_log)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPos (jcBindBlockOC_eq bindOps anchorOps repP_drawFields)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TailKs (jOpsOC_allQ_key)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KeysQ (allQ_log)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VLogF (ocBind_assoc)

/-! ## 1. Twin triples (any chain encoding) -/

section W

variable {It : Type} {L : ℕ} (C : ChainEnc It (QB L) Dig) (H : QB L → Dig) (its : List It) {α β : Type}

/-- **A twin triple**: `PosCh.TrpC` with the post-condition on the twin's value (its record dropped). -/
def TrpW (n : ℕ) (Q : List (QB L × Dig) → α → Prop) (P : List (QB L × Dig)) (x : OC (QB L) Dig (α × List Op)) :
    Prop :=
  TrpC C H its n (fun P' v => Q P' v.1) P x

theorem trpW_mono {n m : ℕ} {Q Q' : List (QB L × Dig) → α → Prop} {P : List (QB L × Dig)}
    {x : OC (QB L) Dig (α × List Op)} (hnm : n ≤ m) (hQ : ∀ P a, Q P a → Q' P a) (h : TrpW C H its n Q P x) :
    TrpW C H its m Q' P x :=
  trpC_mono C H its hnm (fun P v h => hQ P v.1 h) h

theorem trpW_wRet {Q : List (QB L × Dig) → α → Prop} {P : List (QB L × Dig)} (a : α) (h : Q P a) :
    TrpW C H its 0 Q P (wRet a) := by
  show TrpC C H its 0 (fun P' (v : α × List Op) => Q P' v.1) P (OC.ret (a, []))
  exact trpC_ret C H its (Qp := fun P' (v : α × List Op) => Q P' v.1) (P := P) (a, []) h

theorem trpW_wLift {n : ℕ} {Q : List (QB L × Dig) → α → Prop} {P : List (QB L × Dig)} {A : OC (QB L) Dig α}
    (h : TrpC C H its n Q P A) : TrpW C H its n Q P (wLift A) := by
  have h2 := trpC_bind C H its A (fun a => (OC.ret (a, []) : OC (QB L) Dig (α × List Op))) h
    (fun _ a q => trpC_ret C H its (Qp := fun P'' (v : α × List Op) => Q P'' v.1) (a, ([] : List Op)) q)
  exact trpC_mono C H its (le_of_eq (Nat.add_zero n)) (fun _ _ h => h) h2

theorem trpW_wBind {n1 n2 : ℕ} {Q1 : List (QB L × Dig) → α → Prop} {Q2 : List (QB L × Dig) → β → Prop}
    {P : List (QB L × Dig)} {x : OC (QB L) Dig (α × List Op)} {f : α → OC (QB L) Dig (β × List Op)}
    (h1 : TrpW C H its n1 Q1 P x) (h2 : ∀ P' a, Q1 P' a → TrpW C H its n2 Q2 P' (f a)) :
    TrpW C H its (n1 + n2) Q2 P (wBind x f) := by
  unfold wBind TrpW
  refine trpC_bind C H its x _ h1 fun P' p hp => ?_
  have h3 := trpC_bind C H its (f p.1) (fun q => (OC.ret (q.1, p.2 ++ q.2) : OC (QB L) Dig (β × List Op)))
    (h2 P' p.1 hp) (fun _ q hq => trpC_ret C H its (Qp := fun P'' (v : β × List Op) => Q2 P'' v.1) (q.1, p.2 ++ q.2) hq)
  exact trpC_mono C H its (le_of_eq (Nat.add_zero n2)) (fun _ _ h => h) h3

theorem trpW_wOBind {n1 n2 : ℕ} {Q1 : List (QB L × Dig) → Option α → Prop}
    {Q2 : List (QB L × Dig) → Option β → Prop} {P : List (QB L × Dig)} {x : OC (QB L) Dig (Option α × List Op)}
    {k : α → OC (QB L) Dig (Option β × List Op)} (h1 : TrpW C H its n1 Q1 P x)
    (hn : ∀ P', Q1 P' none → Q2 P' none) (h2 : ∀ P' a, Q1 P' (some a) → TrpW C H its n2 Q2 P' (k a)) :
    TrpW C H its (n1 + n2) Q2 P (wOBind x k) := by
  unfold wOBind
  refine trpW_wBind C H its h1 fun P' o ho => ?_
  rcases o with _ | a
  · exact trpW_mono C H its (Nat.zero_le _) (fun _ _ h => h) (trpW_wRet C H its none (hn P' ho))
  · exact h2 P' a ho

end W

/-! ## 2. The pieces at the code's chain -/

section Pieces

variable {L : ℕ} (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L) (H : QB L → Dig) (its : List (ItB L)) (W : List Op)

/-- **A computation asking only outside the run key keeps the position.** -/
theorem trpC_ne {α : Type} (P : List (QB L × Dig)) (t : Tr) (m : ℕ) (hA : AtW key domain H W P t m)
    (A : OC (QB L) Dig α) (h : ∀ e ∈ (A.runLog H).2, e.1.1 ≠ key) :
    TrpC (chainEncB key domain hs L hL) H its 0 (fun P' _ => AtW key domain H W P' t m) P A :=
  ⟨⟨∅, Nat.zero_le _, fun _i e hi => Or.inr (Or.inl
    (ldec_none_of_ne key domain hs hL e.1 (h e (List.mem_of_getElem? hi))))⟩, atW_mono key domain H W _ hA⟩

/-- A transcript at a chain position carries the run key. -/
theorem preW_key (m : ℕ) : ((preW key domain W m).run H).key = key := by
  unfold preW
  rw [OC.run_bind, ZK60.Lib.SegmentRun.JRunSoundClosure.OwnLogJ.jOpsOC_run_key]
  exact (ZK60.Lib.SegmentRun.JRunSoundClosure.OwnLogJ.jcNewOC_keys H domain key).2

variable (hW : Exec.opItems 0 W <+: its.map Subtype.val)
include hW

/-- **`jcOpsN n` of operations within the cap that begin the rest of `W`** (the stage absorbs, the frame's and the
tower's operations): no counted position, the position advanced. -/
theorem opsN_trpW (P : List (QB L × Dig)) (t : Tr) (m n : ℕ) (hA : AtW key domain H W P t m) (ops : List Op)
    (hn : ops.length ≤ n) (hops : ops <+: W.drop m) :
    TrpW (chainEncB key domain hs L hL) H its 0 (fun P' t' => AtW key domain H W P' t' (m + ops.length)) P
      (wLift (jcOpsN n t ops)) := by
  refine trpW_wLift _ H its ?_
  unfold jcOpsN
  rw [List.take_of_length_le hn]
  exact jOpsOC_trpC' key domain hs hL H its W hW P t m hA ops hops

/-- **The source part** re-asks a prefix of the frame's operations: no counted position, the position kept. -/
theorem src_trpW {SrcC FP : Type} (J : ℕ → JParams SrcC FP) (mS nB : ℕ → ℕ) (d0 : SrcC × List Fp2 × List Fp2)
    (j : ℕ) (fr : Core × Option (List UInt8)) (P : List (QB L × Dig)) (t0 : Tr) (m : ℕ)
    (hA : AtW key domain H W P t0 m) (hops : ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep.jcPreOps J mS j fr <+: W.drop m) :
    TrpW (chainEncB key domain hs L hL) H its 0 (fun P' _ => AtW key domain H W P' t0 m) P
      (wLift (jcSrcOCs J nB d0 j fr t0)) :=
  trpW_wLift _ H its (reask_trpC key domain hs hL H its W hW P t0 m hA _ hops _
    (jcSrcOCs_log H J mS nB d0 j fr t0))

/-- **The bind**: the four absorbs and the draws re-asked from the run transcript (a prefix of the tower operations),
then the anchor under `some K_open`: no counted position, the position kept. -/
theorem bind_trpC (kR : Dig) (hkey : key = some kR) (P : List (QB L × Dig)) (tM : Tr) (m : ℕ)
    (hA : AtW key domain H W P tM m) (kOpen : Dig) (hkO : some kOpen ≠ key) (aRoot hRoot : Dig) (va vh : List Fp2)
    (z : Bool) (hbo : bindOps aRoot hRoot va vh ++ List.replicate (va.length + vh.length) .squeeze <+: W.drop m) :
    TrpC (chainEncB key domain hs L hL) H its 0 (fun P' _ => AtW key domain H W P' tM m) P
      (jcBindBlockOC kOpen tM aRoot hRoot va vh z) := by
  have hk : tM.key = some kR := by rw [hA.2.1, preW_key, hkey]
  rw [jcBindBlockOC_eq kOpen tM kR hk, ← ocBind_assoc]
  have hr := repP_bind H (x := jOpsOC tM (bindOps aRoot hRoot va vh))
    (f := fun t4 => jcDrawFieldsOC (L := L) t4 (va.length + vh.length) z) (repP_ops H tM (bindOps aRoot hRoot va vh))
    (fun _ => repP_drawFields H _ (va.length + vh.length) z) (fun h => absurd trivial h)
  refine trpC_mono _ H its (le_of_eq (Nat.add_zero 0)) (fun _ _ h => h)
    (trpC_bind _ H its _ _ (reask_trpC key domain hs hL H its W hW P tM m hA _ hbo _ hr.pfx) fun P' o hP' => ?_)
  rcases o with _ | ⟨ws, t⟩
  · exact trpC_ret _ H its _ hP'
  · refine trpC_ne key domain hs hL H its W P' tM m hP' _ fun e he => ?_
    obtain ⟨n1, n2⟩ := jcNewOC_kl H (fun k => k = some kOpen) (L := L) (ascii "b6b-source-bat-outer-anchor")
      (some kOpen) rfl
    rw [OC.runLog_bind] at he
    rcases List.mem_append.mp he with h1 | h1
    · rw [n1 e h1]
      exact hkO
    · rw [OC.runLog_bind] at h1
      rcases List.mem_append.mp h1 with h2 | h2
      · have h3 : e.1.1 = _ := allQ_log H (jOpsOC_allQ_key _ _) e h2
        rw [h3, n2]
        exact hkO
      · simp [OC.runLog] at h2

/-- **THE TERMINAL PART**: over the cap no query; otherwise the wire decode, the bind, the plan digest and the tower
tail (`KeyTailS`), all keyed outside the run key but the bind's re-ask: no counted position, the position kept. -/
theorem term_trpW {SrcC FP : Type} (kR : Dig) (hkey : key = some kR) (au : AuOC L) (tags : Role → MTag)
    (hau : ∀ s root pos c, ZK60.Lib.SegmentRun.JRunSoundClosure.KeysQ.AllQ
      (ZK60.Lib.SegmentRun.JRunSoundClosure.KeysQ.KQ (L := L) (ZK60.Lib.SegmentRun.JRunSoundClosure.KeysQ.RoleK tags))
      (au tags s root pos c))
    (cfg : BlockCfg) (F : FirstOCT L SrcC FP)
    (hF : ∀ sc cx ws a h fp, HT H (TwK cfg.kOpen tags) (F.repT sc cx ws a h fp)
      (OQ fun b : Batch => b.tr.key = some cfg.kOpen))
    (hne : ∀ k, TwK cfg.kOpen tags k → k ≠ key)
    (hdec : ∀ sc a h bytes, ∀ e ∈ ((jcDecTowerOC cfg.later (F.dec sc a h) bytes).runLog H).2, e.1.1 ≠ key)
    (nB : ℕ → ℕ) (j : ℕ) (fr : Core × Option (List UInt8)) (sc : SrcC × List Fp2 × List Fp2)
    (P : List (QB L × Dig)) (tM : Tr) (m : ℕ) (hA : AtW key domain H W P tM m)
    (hbo : bindOps fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 ++ List.replicate (sc.2.1.length + sc.2.2.length) .squeeze
      <+: W.drop m) :
    TrpW (chainEncB key domain hs L hL) H its 0 (fun P' _ => AtW key domain H W P' tM m) P
      (jcTermOCHT au tags cfg F nB j fr sc tM) := by
  have hkO : some cfg.kOpen ≠ key := hne _ (Or.inl rfl)
  unfold jcTermOCHT
  split_ifs
  · rw [termTowerT_eq]
    refine trpW_mono _ H its (le_refl 0) (fun _ _ h => h) (trpW_wBind _ H its (n1 := 0) (n2 := 0)
      (Q1 := fun P' _ => AtW key domain H W P' tM m) ?_ fun P' o hP' => trpW_wRet _ H its _ hP')
    refine trpW_wOBind _ H its (n1 := 0) (n2 := 0) (Q1 := fun P' _ => AtW key domain H W P' tM m)
      (trpW_wLift _ H its (trpC_ne key domain hs hL H its W P tM m hA _ (hdec _ _ _ _))) (fun _ h => h)
      fun P1 d h1 => ?_
    refine trpW_wOBind _ H its (n1 := 0) (n2 := 0) (Q1 := fun P' _ => AtW key domain H W P' tM m)
      (trpW_wLift _ H its (bind_trpC key domain hs hL H its W hW kR hkey P1 tM m h1 cfg.kOpen hkO _ _ _ _ _ hbo))
      (fun _ h => h) fun P2 r h2 => ?_
    refine trpW_wBind _ H its (n1 := 0) (n2 := 0) (Q1 := fun P' _ => AtW key domain H W P' tM m)
      (trpW_wLift _ H its (trpC_ne key domain hs hL H its W P2 tM m h2 _ fun e he =>
        contextT_keys H cfg.kOpen cfg.later r.2.1 (fun k => k ≠ key) hkO e he)) fun P3 cx h3 => ?_
    exact trpC_ne key domain hs hL H its W P3 tM m h3 _ fun e he =>
      hne _ ((ht_tailT H au tags hau cfg.kOpen cfg F hF _ cx _ _ _ d).1 e he)
  · exact trpW_wRet _ H its tM hA

end Pieces

/-! ## 3. At S -/

section AtS

open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.ProtocolClassify (ClsStmt)
open ZK60.J.Blk (jCfgV2)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBAuS (firstOCTA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KeyTailS (twK_ne_key hauS tailS_keys ht_firstReplayT firstDecodeOC_keysQ)

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (Lq : ℕ) (cfg : JDeployedConfigS Hdr PB Θ R)

/-- **S's terminal part keeps the position**: on S's objects (`auLeaf lrV2OC.oc`, the tags and block configuration at
`sJ`, the first rung `firstOCTA lrV2OC (cfg.pubAt s)`), at the run chain `chainEncB cfg.key cfg.domain`. -/
theorem termS_trpW (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
    (H : QB Lq → Dig) (its : List (ItB Lq)) (W : List Op) (hW : Exec.opItems 0 W <+: its.map Subtype.val)
    (sJ s : ClsStmt Hdr) (nB : ℕ → ℕ) (j : ℕ) (fr : Core × Option (List UInt8))
    (sc : BlockSrc × List Fp2 × List Fp2) (P : List (QB Lq × Dig)) (tM : Tr) (m : ℕ)
    (hA : AtW cfg.key cfg.domain H W P tM m)
    (hbo : bindOps fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 ++ List.replicate (sc.2.1.length + sc.2.2.length) .squeeze
      <+: W.drop m) :
    TrpW (chainEncB cfg.key cfg.domain hs Lq hL) H its 0 (fun P' _ => AtW cfg.key cfg.domain H W P' tM m) P
      (jcTermOCHT (auLeaf (lrV2OC (L := Lq)).oc) (cfg.pubAt sJ).tags
        (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog) (firstOCTA lrV2OC (cfg.pubAt s)) nB j fr sc tM) :=
  term_trpW cfg.key cfg.domain hs hL H its W hW ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Keys.jV2StageTranscript
    cfg.hkeys.key _ cfg.P₀.towerTags (hauS Lq cfg.P₀.towerTags) _ _
    (fun sc cx ws a h fp => ht_firstReplayT H _ cfg.P₀.towerTags (hauS Lq cfg.P₀.towerTags) cfg.P₀.blockKey _ _ true
      sc cx ws a h fp)
    (twK_ne_key cfg)
    (fun sc a h bytes e he => twK_ne_key cfg _ (Or.inr (allQ_log H
      (ZK60.Lib.SegmentRun.JRunSoundClosure.TermPos.jcDecTowerOC_allQ _ _ (fun x => firstDecodeOC_keysQ lrV2OC
        (fun tag s b => ZK60.Lib.SegmentRun.JRunSoundClosure.KeyDecS.lrV2OC_keysQ tag s b) cfg.P₀.towerTags _ _ _ x)
        bytes) e he)))
    nB j fr sc P tM m hA hbo

end AtS

/-! ## Non-vacuity -/

section NonVac

/-- The fixture's operations: block `0`'s stage absorbs at the zero digest. -/
def fxOps : List Op := jStageOps 0 zeroDig

/-- The fixture's chain items: those of the operations. -/
def fxIts : List (ItB 256) := []

/-- **Failure control**: two operations are not a prefix of the rest of an empty sequence. -/
theorem fx_pfx_fail : ¬ fxOps <+: ([] : List Op).drop 0 := by
  intro h
  have := h.length_le
  simp [fxOps, jStageOps] at this

/-- The component's non-vacuity (gate convention): at `W = fxOps` the stage absorbs from the fresh transcript are the
next operations of `W` (a premise of `opsN_trpW`, which then advances the position by `2`); with `W` empty the premise
fails (failure control). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List Op
  premises w := w = fxOps
  honestAccepts w := (fxOps <+: w.drop 0 ∧ fxOps.length ≤ 2) ∧ ¬ fxOps <+: ([] : List Op).drop 0

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fxOps, rfl, ⟨List.prefix_refl _, by simp [fxOps, jStageOps]⟩, fx_pfx_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.PosBlkS
