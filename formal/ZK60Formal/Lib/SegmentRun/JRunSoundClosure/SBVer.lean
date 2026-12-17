/-
Profile J v2 (D109), the J7 bundle at S (ruling on FINDING J7b-2, option (a)), part 1: **J's block verifier with
the later chain a parameter**.

J6's block verifier `JBlk.jBlockVerify` runs its tower through `B6bTowerExec.towerVerify`, whose later chain is v1's
`laterChain` (v1 leaves). S checks every block with the rule-`lrV2` tower (`LeafRuleExec.jBlockTowerR lrV2`, later
chain `laterChainR lrV2`). Here every object of the per-block side is restated with the later chain `lc` a parameter:

* `LaterCh` (a later chain at an oracle); **`towerVerifyG`**, **`jBlockTowerG`**, `jTowerTermG`, **`towerStepG`**,
  **`jBlockVerifyG`**, each with its v1 instance (`lc := laterChain H`) EQUAL to the existing object by `rfl`
  (`towerVerify_eqG`, `jBlockTower_eqG`, `jTowerTerm_eqG`, `towerStep_eqG`, `jBlockVerify_eqG`) and its rule-`lr`
  instance (`lc := laterChainR lr H`) equal to `LeafRuleExec`'s twins by `rfl` (`towerVerifyR_eqG`,
  `jBlockTowerR_eqG`);
* `jTowerVerifyG_ops` (the tower moves the outer transcript by `jTowerOps` of its terminal), `jBlockTowerG_verify`,
  `jBlockVerifyG_ok`;
* at an oracle family of later chains `LC` (v1: `laterChain`; S: `laterChainR lrV2`): **`JBlockAccG`**, **`JAccWG`**,
  `jAccWG_of`, **`BAccG`**, J6's events **`evFirstG`**, `evLaterG`, `evMG`, `evEndG`, `evScG`, `evRelG`, `evLkG`,
  `evIOG`, each equal at `LC := laterChain` to the existing one by `rfl`;
* **`jblock_coverG`**, **`jblock_cover_ioG`**: J6's case splits, for EVERY `LC`. The tower enters them only through
  the acceptance `JAccWG` carries (the case split reads `acc`, the extraction and the slot records): no step uses the
  tower's semantics.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): on a toy oracle the rule-`lrV2` and rule-`lrV1` later chains differ
(`LeafRuleExec.leafRule_fixture`'s leaves), so the parameter matters; the v1 instance is the existing verifier.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.JRunHdr
import ZK60Formal.JRunSound
import ZK60Formal.Lib.SegmentRun.JPrivacy.LeafRuleExec
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role LaterGeo Batch LaterTail)
open ZK60.Circuit (gP GF)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule laterChainR towerVerifyR jBlockTowerR)
open scoped ENNReal

/-! ## 1. The block tower with the later chain a parameter -/

/-- **A later chain at an oracle**: the tags, the NTT log, the later geometry, the W2 root, the first rung's W2 batch
and the decoded tail give the terminal transcript (v1: `laterChain H`; rule `lr`: `laterChainR lr H`). -/
abbrev LaterCh := (Role → MTag) → ℕ → LaterGeo → Dig → Batch → LaterTail → Option Tr

section Tower

variable (H : HIn → Dig)

/-- **J5's block tower with the later chain `lc`** (`B6bTowerExec.towerVerify` with `laterChain H` replaced). -/
def towerVerifyG {FP : Type} (lc : LaterCh) (tags : Role → MTag) (C : BlockCfg) (first : FirstBlock FP) (outer : Tr)
    (aRoot hRoot : Dig) (va vh : List Fp2) (bytes : List UInt8) : Option Tr := do
  let (fp, tail) ← ZK60.B6b.TowerExec.decodeTower C.later (first.decode aRoot hRoot) bytes
  let (trial, parent, ws) ← ZK60.B6b.TowerExec.bindBlock H C.kOpen outer aRoot hRoot va vh C.allowZero
  let b2 ← first.replay (ZK60.B6b.TowerExec.context H C.kOpen C.later parent) ws aRoot hRoot fp
  let terminal ← lc tags C.nttLog C.later (first.w2Root fp) b2 tail
  pure (ZK60.B6b.TowerExec.absorbTerminal H trial terminal)

/-- **The v1 instance is J5's tower.** -/
theorem towerVerify_eqG {FP : Type} (tags : Role → MTag) (C : BlockCfg) (first : FirstBlock FP) (outer : Tr)
    (aRoot hRoot : Dig) (va vh : List Fp2) (bytes : List UInt8) :
    ZK60.B6b.TowerExec.towerVerify H tags C first outer aRoot hRoot va vh bytes
      = towerVerifyG H (ZK60.B6b.TowerExec.laterChain H) tags C first outer aRoot hRoot va vh bytes := rfl

/-- **The rule-`lr` instance is `LeafRuleExec.towerVerifyR lr`.** -/
theorem towerVerifyR_eqG (lr : LeafRule) {FP : Type} (tags : Role → MTag) (C : BlockCfg) (first : FirstBlock FP)
    (outer : Tr) (aRoot hRoot : Dig) (va vh : List Fp2) (bytes : List UInt8) :
    towerVerifyR lr H tags C first outer aRoot hRoot va vh bytes
      = towerVerifyG H (laterChainR lr H) tags C first outer aRoot hRoot va vh bytes := rfl

/-- **The tower's terminal at the later chain `lc`** (`JRunHdr.jTowerTerm` with `laterChain H` replaced). -/
def jTowerTermG {FP : Type} (lc : LaterCh) (tags : Role → MTag) (cfg : BlockCfg) (first : FirstBlock FP)
    (outer : Tr) (aRoot hRoot : Dig) (va vh : List Fp2) (bytes : List UInt8) : Option Tr := do
  let (fp, tail) ← ZK60.B6b.TowerExec.decodeTower cfg.later (first.decode aRoot hRoot) bytes
  let (_, parent, ws) ← ZK60.B6b.TowerExec.bindBlock H cfg.kOpen outer aRoot hRoot va vh cfg.allowZero
  let b2 ← first.replay (ZK60.B6b.TowerExec.context H cfg.kOpen cfg.later parent) ws aRoot hRoot fp
  lc tags cfg.nttLog cfg.later (first.w2Root fp) b2 tail

theorem jTowerTerm_eqG {FP : Type} (tags : Role → MTag) (cfg : BlockCfg) (first : FirstBlock FP) (outer : Tr)
    (aRoot hRoot : Dig) (va vh : List Fp2) (bytes : List UInt8) :
    jTowerTerm H tags cfg first outer aRoot hRoot va vh bytes
      = jTowerTermG H (ZK60.B6b.TowerExec.laterChain H) tags cfg first outer aRoot hRoot va vh bytes := rfl

/-- **The tower at any later chain moves the outer transcript by `jTowerOps`** of its terminal (twin of
`JRunHdr.jTowerVerify_ops`; the later chain is only the terminal's source). -/
theorem jTowerVerifyG_ops {FP : Type} (lc : LaterCh) (tags : Role → MTag) (cfg : BlockCfg) (first : FirstBlock FP)
    (outer : Tr) (aRoot hRoot : Dig) (va vh : List Fp2) (bytes : List UInt8) (t' : Tr)
    (h : towerVerifyG H lc tags cfg first outer aRoot hRoot va vh bytes = some t') :
    ∃ term, jTowerTermG H lc tags cfg first outer aRoot hRoot va vh bytes = some term
      ∧ t' = runOps H outer (jTowerOps aRoot hRoot va vh term) := by
  cases hd : ZK60.B6b.TowerExec.decodeTower cfg.later (first.decode aRoot hRoot) bytes with
  | none => simp [towerVerifyG, hd] at h
  | some d =>
    obtain ⟨fp, tail⟩ := d
    cases hb : ZK60.B6b.TowerExec.bindBlock H cfg.kOpen outer aRoot hRoot va vh cfg.allowZero with
    | none => simp [towerVerifyG, hd, hb] at h
    | some r =>
      obtain ⟨trial, parent, ws⟩ := r
      cases hr : first.replay (ZK60.B6b.TowerExec.context H cfg.kOpen cfg.later parent) ws aRoot hRoot fp with
      | none => simp [towerVerifyG, hd, hb, hr] at h
      | some b2 =>
        cases hl : lc tags cfg.nttLog cfg.later (first.w2Root fp) b2 tail with
        | none => simp [towerVerifyG, hd, hb, hr, hl] at h
        | some term =>
          simp only [towerVerifyG, hd, hb, hr, hl, Option.bind_eq_bind, Option.bind_some,
            Option.pure_def, Option.some.injEq] at h
          refine ⟨term, by simp [jTowerTermG, hd, hb, hr, hl], ?_⟩
          rw [← h, jBindBlock_ops H cfg.kOpen outer aRoot hRoot va vh cfg.allowZero trial parent ws hb, jTowerOps]
          simp only [runOps_append]
          rfl

/-- **J1's block tower with the later chain `lc`** (`JRunBridge.jBlockTower` with `laterChain H` replaced). -/
def jBlockTowerG {SrcC FP : Type} (lc : LaterCh) (tags : Role → MTag) (cfg : BlockCfg)
    (first : SrcC → FirstBlock FP) :
    ZK60.B6b.BlockTowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig (SrcC × List Fp2 × List Fp2) (List UInt8) where
  geom := ZK60.B6b.blockTowerV2
  bind outer roots cl :=
    (ZK60.B6b.TowerExec.bindBlock H cfg.kOpen outer roots.1 roots.2 cl.2.1 cl.2.2 cfg.allowZero).map
      fun r => (r.1, (cl.1, r.2.1, r.2.2, r.1))
  rungs cs roots bytes := do
    let (fp, tail) ← ZK60.B6b.TowerExec.decodeTower cfg.later ((first cs.1).decode roots.1 roots.2) bytes
    let b2 ← (first cs.1).replay (ZK60.B6b.TowerExec.context H cfg.kOpen cfg.later cs.2.1) cs.2.2.1 roots.1 roots.2 fp
    let terminal ← lc tags cfg.nttLog cfg.later ((first cs.1).w2Root fp) b2 tail
    pure (cs.1, cs.2.1, cs.2.2.1, terminal)
  absorbTerminal parent cs := ZK60.B6b.TowerExec.absorbTerminal H parent cs.2.2.2

/-- **The v1 instance is J1's block tower.** -/
theorem jBlockTower_eqG {SrcC FP : Type} (tags : Role → MTag) (cfg : BlockCfg) (first : SrcC → FirstBlock FP) :
    jBlockTower H tags cfg first = jBlockTowerG H (ZK60.B6b.TowerExec.laterChain H) tags cfg first := rfl

/-- **The rule-`lr` instance is `LeafRuleExec.jBlockTowerR lr`** (S's block tower at `lr := lrV2`). -/
theorem jBlockTowerR_eqG (lr : LeafRule) {SrcC FP : Type} (tags : Role → MTag) (cfg : BlockCfg)
    (first : SrcC → FirstBlock FP) :
    jBlockTowerR lr H tags cfg first = jBlockTowerG H (laterChainR lr H) tags cfg first := rfl

/-- **The interface's tower is `towerVerifyG`** (twin of `JRunBridge.jBlockTower_verify`). -/
theorem jBlockTowerG_verify {SrcC FP : Type} (lc : LaterCh) (tags : Role → MTag) (cfg : BlockCfg)
    (first : SrcC → FirstBlock FP) (a h : Dig) (sc : SrcC) (va vh : List Fp2) (bytes : List UInt8) (t : Tr) :
    ZK60.B6b.towerVerify (jBlockTowerG H lc tags cfg first) a h (sc, va, vh) bytes t
      = towerVerifyG H lc tags cfg (first sc) t a h va vh bytes := by
  unfold ZK60.B6b.towerVerify ZK60.B6b.TowerIface.verify towerVerifyG jBlockTowerG
  dsimp only
  cases hd : ZK60.B6b.TowerExec.decodeTower cfg.later ((first sc).decode a h) bytes with
  | none =>
    cases hb : ZK60.B6b.TowerExec.bindBlock H cfg.kOpen t a h va vh cfg.allowZero with
    | none => simp
    | some r => simp [hd]
  | some d =>
    obtain ⟨fp, tail⟩ := d
    cases hb : ZK60.B6b.TowerExec.bindBlock H cfg.kOpen t a h va vh cfg.allowZero with
    | none => simp
    | some r =>
      obtain ⟨trial, parent, ws⟩ := r
      cases hr : (first sc).replay (ZK60.B6b.TowerExec.context H cfg.kOpen cfg.later parent) ws a h fp with
      | none => simp [hd, hr]
      | some b2 =>
        cases hl : lc tags cfg.nttLog cfg.later ((first sc).w2Root fp) b2 tail with
        | none => simp [hd, hr, hl]
        | some term => simp [hd, hr, hl]

end Tower

/-! ## 2. J's block verifier with the later chain a parameter -/

section Verify

variable (H : HIn → Dig)

/-- **The compact A/H opening at the later chain `lc`** (`JBlk.towerStep` with `towerVerifyG`). -/
def towerStepG {SrcC FP : Type} (lc : LaterCh) (J : JParams SrcC FP) (aRoot hRoot : Dig) (ac hc : List Block.ZClaim)
    (bytes : List UInt8) (t : Tr) : Option Tr := do
  let (hs, bal) ← splitLast hc
  guard (balanceOk bal = true)
  let sc ← J.srcEval ac hs bal
  towerVerifyG H lc J.tags J.cfg (J.first sc) t aRoot hRoot (ac.map Block.ZClaim.value)
    (hs.map Block.ZClaim.value ++ [Fp2.zero]) bytes

theorem towerStep_eqG {SrcC FP : Type} (J : JParams SrcC FP) (aRoot hRoot : Dig) (ac hc : List Block.ZClaim)
    (bytes : List UInt8) (t : Tr) :
    towerStep H J aRoot hRoot ac hc bytes t
      = towerStepG H (ZK60.B6b.TowerExec.laterChain H) J aRoot hRoot ac hc bytes t := rfl

/-- **J's block verifier at the later chain `lc`** (`JBlk.jBlockVerify` with `towerStepG`; every other check is
J6's). -/
def jBlockVerifyG {SrcC FP : Type} (lc : LaterCh) (J : JParams SrcC FP) (k : ℕ) (core : Core)
    (b6b : Option (List UInt8)) (t : Tr) : Option (List (Lane × TermClaim) × Tr) := do
  guard (J.revision2 = true)
  guard (J.P.preChecks.toBool = true)
  let bytes ← b6b
  guard (legacyEmpty core.aOpen = true ∧ legacyEmpty core.hOpen = true)
  guard ((pathsDepth "M" J.P.maskPath 0 core.maskOpen.columns).toBool = true)
  guard (J.towerOk = true)
  let (_, _, acc, ios, t) ← (jBlockSlots H J k core t).toOption
  guard ((acc.fs ++ acc.hostFs).length = J.P.nFunctionals)
  let t ← (J.P.maskVerify H core.maskRoot (acc.fs ++ acc.hostFs) core.maskOpen t).toOption
  let t ← towerStepG H lc J core.aRoot core.hRoot acc.claims.a (acc.claims.h ++ [J.P.logupSumClaim]) bytes t
  guard (acc.claims.inp.isEmpty = true ∧ acc.claims.out.isEmpty = true)
  pure (ios, t)

/-- **The v1 instance is J6's block verifier.** -/
theorem jBlockVerify_eqG {SrcC FP : Type} (J : JParams SrcC FP) (k : ℕ) (core : Core) (b6b : Option (List UInt8))
    (t : Tr) : jBlockVerify H J k core b6b t = jBlockVerifyG H (ZK60.B6b.TowerExec.laterChain H) J k core b6b t := rfl

/-- **An acceptance at any later chain is J6's slot run, `M` and an accepting tower step** (twin of
`JBlk.jBlockVerify_ok`; the tower step is carried, not read). -/
theorem jBlockVerifyG_ok {SrcC FP : Type} (lc : LaterCh) (J : JParams SrcC FP) (k : ℕ) (core : Core)
    (b6b : Option (List UInt8)) (t : Tr) (ios : List (Lane × TermClaim)) (t' : Tr)
    (h : jBlockVerifyG H lc J k core b6b t = some (ios, t')) :
    J.revision2 = true ∧ J.P.preChecks = .ok () ∧ legacyEmpty core.aOpen = true ∧ legacyEmpty core.hOpen = true
      ∧ (∃ u, pathsDepth "M" J.P.maskPath 0 core.maskOpen.columns = .ok u) ∧ J.towerOk = true
      ∧ ∃ bytes recs accJ acc t4 t5, b6b = some bytes
        ∧ jBlockSlots H J k core t = .ok ((jBga H J core t).1, recs, accJ, ios, t4)
        ∧ slotsLoop H J.P (jBga H J core t).1.1 (jBga H J core t).1.2.1 (jBga H J core t).1.2.2 [] 0 core.slots {}
            (jHdr H J core t) = .ok (recs, acc, t4)
        ∧ accJ = { acc with claims := accJ.claims } ∧ accJ.claims.a = acc.claims.a ∧ accJ.claims.h = acc.claims.h
        ∧ (acc.fs ++ acc.hostFs).length = J.P.nFunctionals
        ∧ J.P.maskVerify H core.maskRoot (acc.fs ++ acc.hostFs) core.maskOpen t4 = .ok t5
        ∧ towerStepG H lc J core.aRoot core.hRoot acc.claims.a (acc.claims.h ++ [J.P.logupSumClaim]) bytes t5
          = some t'
        ∧ accJ.claims.inp = [] ∧ accJ.claims.out = [] := by
  unfold jBlockVerifyG at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, ZK60.B6b.TowerExec.guard_some_iff, Option.pure_def,
    Option.some.injEq, Prod.exists, Prod.mk.injEq] at h
  obtain ⟨-, hr2, -, hpre, bytes, hb, -, hleg, -, hpath, -, htow, b1, b2, b3, recs, accJ, ios1, t4, hsl, -, hcnt, t5,
    hm, t6, ht, -, hio, hfin⟩ := h
  obtain ⟨u0, hu0⟩ := except_toBool_ok hpre
  cases u0
  obtain ⟨up, hup⟩ := except_toBool_ok hpath
  have hsl' := except_toOption_some hsl
  obtain ⟨hbga, acc, hW, he, ha, hh⟩ := jBlockSlots_sim H J k core t (b1, b2, b3) recs accJ ios1 t4 hsl'
  rw [hbga] at hsl' hW
  obtain ⟨rfl, rfl⟩ := hfin
  have hfs : accJ.fs ++ accJ.hostFs = acc.fs ++ acc.hostFs := by rw [he]
  rw [hfs] at hcnt hm
  rw [ha, hh] at ht
  refine ⟨hr2, hu0, hleg.1, hleg.2, ⟨up, hup⟩, htow, bytes, recs, accJ, acc, t4, t5, hb, hsl', hW, he, ha, hh,
    hcnt, except_toOption_some hm, ht, ?_, ?_⟩
  · simpa using hio.1
  · simpa using hio.2

end Verify

/-! ## 3. The acceptance and J6's events at an oracle family of later chains -/

section Acc

variable {L : ℕ} (LC : (HIn → Dig) → LaterCh)

/-- **J's block verifier at the later chains `LC` accepts** (`JBlk.JBlockAcc` at `jBlockVerifyG`). -/
def JBlockAccG {SrcC FP : Type} (key : Option Dig) (domain : List UInt8) (J : JParams SrcC FP) (k hdrLen : ℕ)
    (G : QB L → Dig) (out : JOut) : Prop :=
  out.1.1.length = hdrLen ∧ (∀ op ∈ out.1.1, op.len ≤ L)
    ∧ ∃ ios t', jBlockVerifyG (liftH G) (LC (liftH G)) J k out.2 out.1.2
      (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) out.1.1) = some (ios, t')

theorem jBlockAcc_eqG {SrcC FP : Type} (key : Option Dig) (domain : List UInt8) (J : JParams SrcC FP)
    (k hdrLen : ℕ) (G : QB L → Dig) (out : JOut) :
    JBlockAcc key domain J k hdrLen G out = JBlockAccG ZK60.B6b.TowerExec.laterChain key domain J k hdrLen G out :=
  rfl

/-- **The acceptance with its W16R2 slot run at the later chains `LC`** (`JBlk.JAccW` at `JBlockAccG`,
`towerStepG`). -/
def JAccWG {SrcC FP : Type} (key : Option Dig) (domain : List UInt8) (J : JParams SrcC FP) (k hdrLen : ℕ)
    (G : QB L → Dig) (out : JOut) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc) : Prop :=
  JBlockAccG LC key domain J k hdrLen G out
    ∧ bga = (jBga (liftH G) J out.2 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) out.1.1)).1
    ∧ ∃ t4 t5 bytes t', slotsLoop (liftH G) J.P bga.1 bga.2.1 bga.2.2 [] 0 out.2.slots {}
        (jHdr (liftH G) J out.2 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) out.1.1)) = .ok (rs, acc, t4)
      ∧ (acc.fs ++ acc.hostFs).length = J.P.nFunctionals
      ∧ J.P.maskVerify (liftH G) out.2.maskRoot (acc.fs ++ acc.hostFs) out.2.maskOpen t4 = .ok t5
      ∧ out.1.2 = some bytes
      ∧ towerStepG (liftH G) (LC (liftH G)) J out.2.aRoot out.2.hRoot acc.claims.a
        (acc.claims.h ++ [J.P.logupSumClaim]) bytes t5 = some t'

theorem jAccW_eqG {SrcC FP : Type} (key : Option Dig) (domain : List UInt8) (J : JParams SrcC FP) (k hdrLen : ℕ)
    (G : QB L → Dig) (out : JOut) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc) :
    JAccW key domain J k hdrLen G out bga rs acc
      = JAccWG ZK60.B6b.TowerExec.laterChain key domain J k hdrLen G out bga rs acc := rfl

/-- **Every acceptance has its W16R2 slot run** (twin of `JBlk.jAccW_of`, for every `LC`). -/
theorem jAccWG_of {SrcC FP : Type} (key : Option Dig) (domain : List UInt8) (J : JParams SrcC FP) (k hdrLen : ℕ)
    (G : QB L → Dig) (out : JOut) (h : JBlockAccG LC key domain J k hdrLen G out) :
    ∃ bga rs acc, JAccWG LC key domain J k hdrLen G out bga rs acc := by
  obtain ⟨hl, hfit, ios, t', hv⟩ := h
  obtain ⟨-, -, -, -, -, -, bytes, recs, accJ, acc, t4, t5, hb, -, hW, he, -, -, hcnt, hm, ht, -, -⟩ :=
    jBlockVerifyG_ok (liftH G) (LC (liftH G)) J k out.2 out.1.2 _ ios t' hv
  exact ⟨_, recs, acc, ⟨hl, hfit, ios, t', hv⟩, rfl, t4, t5, bytes, t', hW, hcnt, hm, hb, ht⟩

end Acc

section Events

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}
variable (LC : (HIn → Dig) → LaterCh)
variable (U : K) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L)

/-- Block `k`'s J verifier at the later chains `LC` accepts (`JRunSound.BAcc` at `JBlockAccG`). -/
def BAccG (k : ℕ) (bi : BlkInst K L SrcC FP S Lay) (G : QB L → Dig) : Prop :=
  JBlockAccG LC key domain bi.jp k bi.hdrLen G (bi.A.run G)

/-- J6's event `hFirst` at the later chains `LC`. -/
def evFirstG (k : ℕ) (bi : BlkInst K L SrcC FP S Lay) (G : QB L → Dig) : Prop :=
  ∃ bga rs acc, JAccWG LC key domain bi.jp k bi.hdrLen G (bi.A.run G) bga rs acc
    ∧ bi.W2Good G ∧ ¬ TowerTrue U bi.jp.P (bi.csX (bcu key domain hs hL bi G) (brt bi G)) acc

/-- J6's event `hLater` at the later chains `LC`. -/
def evLaterG (k : ℕ) (bi : BlkInst K L SrcC FP S Lay) (G : QB L → Dig) : Prop :=
  ∃ bga rs acc, JAccWG LC key domain bi.jp k bi.hdrLen G (bi.A.run G) bga rs acc ∧ ¬ bi.W2Good G

/-- J6's event `hM` at the later chains `LC`. -/
def evMG (k : ℕ) (bi : BlkInst K L SrcC FP S Lay) (G : QB L → Dig) : Prop :=
  ∃ bga rs acc, JAccWG LC key domain bi.jp k bi.hdrLen G (bi.A.run G) bga rs acc
    ∧ ¬ MTrue U (bi.msX (bcu key domain hs hL bi G) (brt bi G)) (acc.fs ++ acc.hostFs)

/-- J6's event `hEnd` at the later chains `LC`. -/
def evEndG (k : ℕ) (bi : BlkInst K L SrcC FP S Lay) (G : QB L → Dig) : Prop :=
  ∃ bga rs acc, JAccWG LC key domain bi.jp k bi.hdrLen G (bi.A.run G) bga rs acc
    ∧ ¬ IOTrue U (bi.csX (bcu key domain hs hL bi G) (brt bi G)) acc

/-- J6's event `hSc` at the later chains `LC`. -/
def evScG (k : ℕ) (bi : BlkInst K L SrcC FP S Lay) (G : QB L → Dig) : Prop :=
  ∃ bga rs acc, JAccWG LC key domain bi.jp k bi.hdrLen G (bi.A.run G) bga rs acc
    ∧ OpenTrue U bi.jp.P (bi.csX (bcu key domain hs hL bi G) (brt bi G))
        (bi.msX (bcu key domain hs hL bi G) (brt bi G)) acc
    ∧ ¬ (∀ j r, rs[j]? = some r → r.claimed.toK U
        = cubeSum (bi.F (bcu key domain hs hL bi G) (brt bi G) j (seenOf bga rs j)))

/-- J6's event `hRel` at the later chains `LC`. -/
def evRelG (k : ℕ) (bi : BlkInst K L SrcC FP S Lay) (G : QB L → Dig) : Prop :=
  ∃ bga rs acc, JAccWG LC key domain bi.jp k bi.hdrLen G (bi.A.run G) bga rs acc
    ∧ OpenTrue U bi.jp.P (bi.csX (bcu key domain hs hL bi G) (brt bi G))
        (bi.msX (bcu key domain hs hL bi G) (brt bi G)) acc
    ∧ (∀ j r, rs[j]? = some r → r.claimed.toK U
        = cubeSum (bi.F (bcu key domain hs hL bi G) (brt bi G) j (seenOf bga rs j)))
    ∧ ¬ ZK60.Layout.W16Rels S bi.Pb Lay bi.Bp (bi.xtE (bcu key domain hs hL bi G) (brt bi G))

/-- J6's event `hLk` at the later chains `LC`. -/
def evLkG (fams : List (ℕ × ℕ)) (k : ℕ) (bi : BlkInst K L SrcC FP S Lay) (G : QB L → Dig) : Prop :=
  ∃ bga rs acc, JAccWG LC key domain bi.jp k bi.hdrLen G (bi.A.run G) bga rs acc
    ∧ OpenTrue U bi.jp.P (bi.csX (bcu key domain hs hL bi G) (brt bi G))
        (bi.msX (bcu key domain hs hL bi G) (brt bi G)) acc
    ∧ (∀ j r, rs[j]? = some r → r.claimed.toK U
        = cubeSum (bi.F (bcu key domain hs hL bi G) (brt bi G) j (seenOf bga rs j)))
    ∧ ¬ ZK60.Layout.W16Lookups S bi.Pb Lay bi.Bp (bi.xtE (bcu key domain hs hL bi G) (brt bi G)) fams

/-- The IO slots' event at the later chains `LC`. -/
def evIOG (π : K → GF) (ix : Ct × Cw → ℕ) (k : ℕ) (bi : BlkInst K L SrcC FP S Lay) (Xb : ℕ → K)
    (G : QB L → Dig) : Prop :=
  ∃ bga rs acc, JAccWG LC key domain bi.jp k bi.hdrLen G (bi.A.run G) bga rs acc
    ∧ OpenTrue U bi.jp.P (bi.csX (bcu key domain hs hL bi G) (brt bi G))
        (bi.msX (bcu key domain hs hL bi G) (brt bi G)) acc
    ∧ (∀ j r, rs[j]? = some r → r.claimed.toK U
        = cubeSum (bi.F (bcu key domain hs hL bi G) (brt bi G) j (seenOf bga rs j)))
    ∧ ¬ BIO key domain hs hL π ix k bi Xb G

/-! ### The v1 instances are J6's objects (`rfl`) -/

theorem bAcc_eqG (k : ℕ) (bi : BlkInst K L SrcC FP S Lay) (G : QB L → Dig) :
    BAcc key domain k bi G = BAccG ZK60.B6b.TowerExec.laterChain key domain k bi G := rfl

theorem evFirst_eqG (k : ℕ) (bi : BlkInst K L SrcC FP S Lay) (G : QB L → Dig) :
    evFirst U key domain hs hL k bi G = evFirstG ZK60.B6b.TowerExec.laterChain U key domain hs hL k bi G := rfl

theorem evLater_eqG (k : ℕ) (bi : BlkInst K L SrcC FP S Lay) (G : QB L → Dig) :
    evLater key domain k bi G = evLaterG ZK60.B6b.TowerExec.laterChain key domain k bi G := rfl

theorem evM_eqG (k : ℕ) (bi : BlkInst K L SrcC FP S Lay) (G : QB L → Dig) :
    evM U key domain hs hL k bi G = evMG ZK60.B6b.TowerExec.laterChain U key domain hs hL k bi G := rfl

theorem evEnd_eqG (k : ℕ) (bi : BlkInst K L SrcC FP S Lay) (G : QB L → Dig) :
    evEnd U key domain hs hL k bi G = evEndG ZK60.B6b.TowerExec.laterChain U key domain hs hL k bi G := rfl

theorem evSc_eqG (k : ℕ) (bi : BlkInst K L SrcC FP S Lay) (G : QB L → Dig) :
    evSc U key domain hs hL k bi G = evScG ZK60.B6b.TowerExec.laterChain U key domain hs hL k bi G := rfl

theorem evRel_eqG (k : ℕ) (bi : BlkInst K L SrcC FP S Lay) (G : QB L → Dig) :
    evRel U key domain hs hL k bi G = evRelG ZK60.B6b.TowerExec.laterChain U key domain hs hL k bi G := rfl

theorem evLk_eqG (fams : List (ℕ × ℕ)) (k : ℕ) (bi : BlkInst K L SrcC FP S Lay) (G : QB L → Dig) :
    evLk U key domain hs hL fams k bi G = evLkG ZK60.B6b.TowerExec.laterChain U key domain hs hL fams k bi G := rfl

theorem evIO_eqG (π : K → GF) (ix : Ct × Cw → ℕ) (k : ℕ) (bi : BlkInst K L SrcC FP S Lay) (Xb : ℕ → K)
    (G : QB L → Dig) :
    evIO U key domain hs hL π ix k bi Xb G
      = evIOG ZK60.B6b.TowerExec.laterChain U key domain hs hL π ix k bi Xb G := rfl

/-! ### J6's case splits for every later chain: the tower's semantics is not used -/

/-- **J6's case split at ANY later chains `LC`** (twin of `JRunSound.jblock_cover`): if block `k`'s verifier accepts
and `BlockSat` fails, one of J6's seven events holds. The proof reads the acceptance only through `jAccWG_of`; the
split is on `W2Good`, `TowerTrue` (of `acc`), `MTrue`, `IOTrue`, the claimed sums and the layout's relations. -/
theorem jblock_coverG (fams : List (ℕ × ℕ)) (hF : ZK60.Circuit.FamsOK fams) (hW : ZK60.Layout.W16Widths S fams)
    (h24 : S.h24 = true) (k : ℕ) (bi : BlkInst K L SrcC FP S Lay) (G : QB L → Dig)
    (hacc : BAccG LC key domain k bi G) (hns : ¬ BSat key domain hs hL bi G) :
    evFirstG LC U key domain hs hL k bi G ∨ evLaterG LC key domain k bi G ∨ evMG LC U key domain hs hL k bi G
      ∨ evEndG LC U key domain hs hL k bi G ∨ evScG LC U key domain hs hL k bi G
      ∨ evRelG LC U key domain hs hL k bi G ∨ evLkG LC U key domain hs hL fams k bi G := by
  obtain ⟨bga, rs, acc, hw⟩ := jAccWG_of LC key domain bi.jp k bi.hdrLen G (bi.A.run G) hacc
  by_cases hw2 : bi.W2Good G
  · by_cases ht : TowerTrue U bi.jp.P (bi.csX (bcu key domain hs hL bi G) (brt bi G)) acc
    · by_cases hm : MTrue U (bi.msX (bcu key domain hs hL bi G) (brt bi G)) (acc.fs ++ acc.hostFs)
      · by_cases hio : IOTrue U (bi.csX (bcu key domain hs hL bi G) (brt bi G)) acc
        · have ho := (openTrue_iff U bi.jp.P _ _ acc).mpr ⟨ht, hio, hm⟩
          by_cases hcl : ∀ j r, rs[j]? = some r → r.claimed.toK U
              = cubeSum (bi.F (bcu key domain hs hL bi G) (brt bi G) j (seenOf bga rs j))
          · by_cases hrel : ZK60.Layout.W16Rels S bi.Pb Lay bi.Bp (bi.xtE (bcu key domain hs hL bi G) (brt bi G))
            · by_cases hlk : ZK60.Layout.W16Lookups S bi.Pb Lay bi.Bp
                  (bi.xtE (bcu key domain hs hL bi G) (brt bi G)) fams
              · exact absurd (ZK60.Layout.blockSat_of_slots bi.Pb Lay bi.Bp _ fams hF hW h24 hrel hlk) hns
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨bga, rs, acc, hw, ho, hcl, hlk⟩)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨bga, rs, acc, hw, ho, hcl, hrel⟩)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨bga, rs, acc, hw, ho, hcl⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨bga, rs, acc, hw, hio⟩)))
      · exact Or.inr (Or.inr (Or.inl ⟨bga, rs, acc, hw, hm⟩))
    · exact Or.inl ⟨bga, rs, acc, hw, hw2, ht⟩
  · exact Or.inr (Or.inl ⟨bga, rs, acc, hw, hw2⟩)

omit [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj] [Fintype Cd] [Fintype Cf]
  [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd] [DecidableEq Cf] in
/-- **J6's case split for the boundary tie at ANY later chains `LC`** (twin of `JRunSound.jblock_cover_io`). -/
theorem jblock_cover_ioG (π : K → GF) (ix : Ct × Cw → ℕ) (k : ℕ) (bi : BlkInst K L SrcC FP S Lay) (Xb : ℕ → K)
    (G : QB L → Dig) (hacc : BAccG LC key domain k bi G) (hn : ¬ BIO key domain hs hL π ix k bi Xb G) :
    evFirstG LC U key domain hs hL k bi G ∨ evLaterG LC key domain k bi G ∨ evMG LC U key domain hs hL k bi G
      ∨ evEndG LC U key domain hs hL k bi G ∨ evScG LC U key domain hs hL k bi G
      ∨ evIOG LC U key domain hs hL π ix k bi Xb G := by
  obtain ⟨bga, rs, acc, hw⟩ := jAccWG_of LC key domain bi.jp k bi.hdrLen G (bi.A.run G) hacc
  by_cases hw2 : bi.W2Good G
  · by_cases ht : TowerTrue U bi.jp.P (bi.csX (bcu key domain hs hL bi G) (brt bi G)) acc
    · by_cases hm : MTrue U (bi.msX (bcu key domain hs hL bi G) (brt bi G)) (acc.fs ++ acc.hostFs)
      · by_cases hio : IOTrue U (bi.csX (bcu key domain hs hL bi G) (brt bi G)) acc
        · have ho := (openTrue_iff U bi.jp.P _ _ acc).mpr ⟨ht, hio, hm⟩
          by_cases hcl : ∀ j r, rs[j]? = some r → r.claimed.toK U
              = cubeSum (bi.F (bcu key domain hs hL bi G) (brt bi G) j (seenOf bga rs j))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨bga, rs, acc, hw, ho, hcl, hn⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨bga, rs, acc, hw, ho, hcl⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨bga, rs, acc, hw, hio⟩)))
      · exact Or.inr (Or.inr (Or.inl ⟨bga, rs, acc, hw, hm⟩))
    · exact Or.inl ⟨bga, rs, acc, hw, hw2, ht⟩
  · exact Or.inr (Or.inl ⟨bga, rs, acc, hw, hw2⟩)

end Events

/-! ## 4. Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV1 lrV2 colLeafR toyH toyDig leafRule_fixture)

/-- The component's non-vacuity: the two leaf rules give different leaves (so `LC` matters), and the v1 instance of the
generic tower is J5's (the parameter reproduces the existing verifier). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Dig
  premises s := s = toyDig 1
  honestAccepts s :=
    colLeafR lrV1 toyH MTag.legacy [Fp.zero] s ≠ colLeafR lrV2 toyH MTag.legacy [Fp.zero] s
      ∧ ∀ (tags : Role → MTag) (C : BlockCfg) (first : FirstBlock Unit) (outer : Tr) (va vh : List Fp2)
          (bytes : List UInt8),
        ZK60.B6b.TowerExec.towerVerify toyH tags C first outer s s va vh bytes
          = towerVerifyG toyH (ZK60.B6b.TowerExec.laterChain toyH) tags C first outer s s va vh bytes

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨toyDig 1, rfl, leafRule_fixture.1, fun tags C first outer va vh bytes =>
    towerVerify_eqG toyH tags C first outer (toyDig 1) (toyDig 1) va vh bytes⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer
