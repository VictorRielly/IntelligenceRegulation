/-
D102 step 7, lane J7 CLOSURE (profile J, `w16b6j-dev-v1`), the H-INDEXED FIRST RUNG (finding 2 of the closure
inventory, coordinator ruling 2026-12-05T03:16:15Z item 1), part 1: **the first rung as a function of the oracle,
with an oracle-computation representation of its decode and replay, and the block tower's terminal computed through
it.**

The run chain fixes `first : SrcC → FirstBlock FP` independently of the oracle (`jBlockTower (liftH G) tags cfg first`,
`JRunBridge.lean`), while J's installed first rung queries the hash oracle: `firstBlock H …` replays with
`firstBlockReplay H …` (`B6bFirstExec.lean`) and its wire decoder expands Merkle multiproofs with `H`
(`JHonest/BlockFirstWire.lean`, `decode H …`). Nothing existing is changed here; the additive objects are:

* `FirstOC L SrcC FP`: an oracle-indexed first rung `fH : (HIn → Dig) → SrcC → FirstBlock FP` together with oracle
  computations `dec` (the decode) and `rep` (the replay), each with run EQUAL to the field of `fH (liftH G)` on every
  input and every oracle, uniform query budgets `qd`, `qr`, and an oracle-free W2 root reader `w2`. Every field is a
  property of the given computations (no field states a conclusion of a soundness theorem); `FirstOC.ofPure` builds
  one from any oracle-free first rung (the old model, budgets `0`).
* `jcDecTowerOC`: the tower wire's decode (`decodeTower`) with the first rung's decode asked, run EQUAL to
  `decodeTower` at the decode `fun x => (fdec x).run G` (`jcDecTowerOC_run`); budget the first decode's.
* `jcTermTowerOCH`: the block tower's terminal (`jTowerTerm`) at `fH (liftH G)` as one oracle computation
  (`jcTermTowerOCH_run`), budget `qd + ((8 + |va| + |vh|) + (4 + (qr + jcChainB cfg.later)))`; the suffix is
  `TermBase.jcLaterChainOC`, unchanged.
* `jcTermOCH` (the terminal part `BlkRep.jcBlkOC` takes, capped as `TermRep.jcTermOC`), `JcTermRepH`, `JcLenRepH`
  (the closure's `JcTermRep`/`JcLenRep` with the tower at `fH (liftH G)`), and **`jcTermRepH`**: `JcTermRepH` for
  `jcTermOCH` from the cap `JcLenRepH` alone (as `TermRep.jcTermRep`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): with the pure first rung of `BlkRep.ncJP`, over the cap (one A value,
cap `0`) the terminal part answers the incoming transcript with no query (`ncTermH_capped`); failure fixture
`ncDecTower_short`: a tower wire shorter than the 8-byte magic is refused with no query, whatever the first decode.
`FirstOC.ofPure_term` checks that the old model is the special case (same terminal as `TermRep.jcTermTowerOC`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.TermRep
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermReplay
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermBase
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermRep

/-! ## 1. The oracle-indexed first rung and its oracle computations -/

/-- **An oracle-indexed first rung with its oracle-computation representation**: the rung `fH H sc` at every oracle,
its decode `dec` and replay `rep` as oracle computations whose run is the rung's decode and replay at `liftH G`, on
every input, within the uniform budgets `qd` and `qr`; the W2 root read from the decoded rung without the oracle. -/
structure FirstOC (L : ℕ) (SrcC FP : Type) where
  fH : (HIn → Dig) → SrcC → FirstBlock FP
  dec : SrcC → Dig → Dig → List UInt8 → OC (QB L) Dig (Option FP)
  rep : SrcC → Dig → List Fp2 → Dig → Dig → FP → OC (QB L) Dig (Option Batch)
  w2 : SrcC → FP → Dig
  qd : ℕ
  qr : ℕ
  dec_run : ∀ (G : QB L → Dig) (sc : SrcC) (a h : Dig) (b : List UInt8),
    (dec sc a h b).run G = (fH (liftH G) sc).decode a h b
  rep_run : ∀ (G : QB L → Dig) (sc : SrcC) (cx : Dig) (ws : List Fp2) (a h : Dig) (fp : FP),
    (rep sc cx ws a h fp).run G = (fH (liftH G) sc).replay cx ws a h fp
  w2_eq : ∀ (G : QB L → Dig) (sc : SrcC) (fp : FP), (fH (liftH G) sc).w2Root fp = w2 sc fp
  dec_bd : ∀ (sc : SrcC) (a h : Dig) (b : List UInt8), (dec sc a h b).Bounded qd
  rep_bd : ∀ (sc : SrcC) (cx : Dig) (ws : List Fp2) (a h : Dig) (fp : FP), (rep sc cx ws a h fp).Bounded qr

variable {L : ℕ} {SrcC FP : Type}

/-- **The old model as a special case**: an oracle-free first rung, decode and replay answered with no query. -/
def FirstOC.ofPure (f : SrcC → FirstBlock FP) : FirstOC L SrcC FP where
  fH _ := f
  dec sc a h b := .ret ((f sc).decode a h b)
  rep sc cx ws a h fp := .ret ((f sc).replay cx ws a h fp)
  w2 sc := (f sc).w2Root
  qd := 0
  qr := 0
  dec_run _ _ _ _ _ := rfl
  rep_run _ _ _ _ _ _ _ := rfl
  w2_eq _ _ _ := rfl
  dec_bd _ _ _ _ := trivial
  rep_bd _ _ _ _ _ _ := trivial

theorem FirstOC.dec_fun (F : FirstOC L SrcC FP) (G : QB L → Dig) (sc : SrcC) (a h : Dig) :
    (fun b => (F.dec sc a h b).run G) = (F.fH (liftH G) sc).decode a h := by
  funext b
  exact F.dec_run G sc a h b

/-! ## 2. The tower wire's decode with the first decode asked -/

/-- **`decodeTower` with the first rung's decode an oracle computation**: the magic, the first rung's length and
bytes (pure), the first decode (asked), the later rungs' tail (pure). -/
def jcDecTowerOC (Gm : LaterGeo) (fdec : List UInt8 → OC (QB L) Dig (Option FP)) (b : List UInt8) :
    OC (QB L) Dig (Option (FP × LaterTail)) :=
  match rdTake 8 b with
  | some (m, r) =>
    if m = towerMagic then
      match ZK60.B6b.TowerExec.rdU32 r with
      | some (n, r) =>
        match rdTake n r with
        | some (first, r) =>
          (fdec first).bind fun o =>
            match o with
            | some fp =>
              match rdTail Gm r with
              | some (t, []) => .ret (some (fp, t))
              | _ => .ret none
            | none => .ret none
        | none => .ret none
      | none => .ret none
    else .ret none
  | none => .ret none

theorem jcDecTowerOC_run (G : QB L → Dig) (Gm : LaterGeo) (fdec : List UInt8 → OC (QB L) Dig (Option FP))
    (b : List UInt8) : (jcDecTowerOC Gm fdec b).run G = decodeTower Gm (fun x => (fdec x).run G) b := by
  unfold jcDecTowerOC decodeTower
  cases rdTake 8 b with
  | none => rfl
  | some p =>
    obtain ⟨m, r⟩ := p
    dsimp only
    by_cases hm : m = towerMagic
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hm), ite_eq_left_of_eq_true _ _ (eq_true hm)]
      cases ZK60.B6b.TowerExec.rdU32 r with
      | none => rfl
      | some p1 =>
        obtain ⟨n, r1⟩ := p1
        dsimp only
        cases rdTake n r1 with
        | none => rfl
        | some p2 =>
          obtain ⟨f, r2⟩ := p2
          dsimp only
          rw [OC.run_bind]
          cases (fdec f).run G with
          | none => rfl
          | some fp =>
            dsimp only
            cases rdTail Gm r2 with
            | none => rfl
            | some p3 =>
              obtain ⟨t, rest⟩ := p3
              cases rest with
              | nil => rfl
              | cons x xs => rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hm), ite_eq_right_of_eq_false _ _ (eq_false hm)]
      rfl

theorem jcDecTowerOC_bounded (Gm : LaterGeo) (fdec : List UInt8 → OC (QB L) Dig (Option FP)) (q : ℕ)
    (hf : ∀ x, (fdec x).Bounded q) (b : List UInt8) : (jcDecTowerOC Gm fdec b).Bounded q := by
  unfold jcDecTowerOC
  cases rdTake 8 b with
  | none => trivial
  | some p =>
    obtain ⟨m, r⟩ := p
    dsimp only
    split_ifs
    · cases ZK60.B6b.TowerExec.rdU32 r with
      | none => trivial
      | some p1 =>
        obtain ⟨n, r1⟩ := p1
        dsimp only
        cases rdTake n r1 with
        | none => trivial
        | some p2 =>
          obtain ⟨f, r2⟩ := p2
          dsimp only
          refine OC.Bounded.mono (q := q + 0) (OC.Bounded.bind (hf f) fun o => ?_) (by omega)
          rcases o with _ | fp
          · trivial
          · dsimp only
            rcases rdTail Gm r2 with _ | ⟨t, _ | ⟨x, xs⟩⟩ <;> trivial
    · trivial

/-! ## 3. The block tower's terminal at the oracle-indexed first rung -/

/-- **`jTowerTerm` at `fH (liftH G)` as an oracle computation**: the wire decode with the first decode asked, the
bind, the child digest, the first replay (asked), the later chain. -/
def jcTermTowerOCH (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOC L SrcC FP) (sc : SrcC) (outer : Tr)
    (aRoot hRoot : Dig) (va vh : List Fp2) (bytes : List UInt8) : OC (QB L) Dig (Option Tr) :=
  jcOBind (jcDecTowerOC cfg.later (F.dec sc aRoot hRoot) bytes) fun d =>
    jcOBind (jcBindBlockOC cfg.kOpen outer aRoot hRoot va vh cfg.allowZero) fun r =>
      (jcContextOC cfg.kOpen cfg.later r.2.1).bind fun cx =>
        jcOBind (F.rep sc cx r.2.2 aRoot hRoot d.1) fun b2 =>
          jcLaterChainOC tags cfg.nttLog cfg.later (F.w2 sc d.1) b2 d.2

theorem jcTermTowerOCH_run (G : QB L → Dig) (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOC L SrcC FP)
    (sc : SrcC) (outer : Tr) (aRoot hRoot : Dig) (va vh : List Fp2) (bytes : List UInt8) :
    (jcTermTowerOCH tags cfg F sc outer aRoot hRoot va vh bytes).run G
      = jTowerTerm (liftH G) tags cfg (F.fH (liftH G) sc) outer aRoot hRoot va vh bytes := by
  unfold jcTermTowerOCH jTowerTerm
  rw [jcOBind_run, jcDecTowerOC_run, F.dec_fun G sc aRoot hRoot]
  cases decodeTower cfg.later ((F.fH (liftH G) sc).decode aRoot hRoot) bytes with
  | none => rfl
  | some d =>
    obtain ⟨fp, tail⟩ := d
    rw [jcOB_some]
    dsimp only
    rw [jcOBind_run, jcBindBlockOC_run]
    cases bindBlock (liftH G) cfg.kOpen outer aRoot hRoot va vh cfg.allowZero with
    | none => rfl
    | some r =>
      obtain ⟨trial, parent, ws⟩ := r
      simp only [jcOB_some]
      rw [OC.run_bind, jcContextOC_run, jcOBind_run, F.rep_run]
      cases (F.fH (liftH G) sc).replay (context (liftH G) cfg.kOpen cfg.later parent) ws aRoot hRoot fp with
      | none => rfl
      | some b2 =>
        simp only [jcOB_some]
        rw [jcLaterChainOC_run, F.w2_eq]

theorem jcTermTowerOCH_bounded (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOC L SrcC FP) (sc : SrcC)
    (outer : Tr) (aRoot hRoot : Dig) (va vh : List Fp2) (bytes : List UInt8) :
    (jcTermTowerOCH tags cfg F sc outer aRoot hRoot va vh bytes).Bounded
      (F.qd + ((8 + (va.length + vh.length)) + (4 + (F.qr + jcChainB cfg.later)))) :=
  jcOBind_bounded (jcDecTowerOC_bounded cfg.later _ F.qd (F.dec_bd sc aRoot hRoot) bytes) fun d =>
    jcOBind_bounded (jcBindBlockOC_bounded (L := L) _ _ _ _ _ _ _) fun r =>
      OC.Bounded.bind (jcContextOC_bounded (L := L) _ _ _) fun cx =>
        jcOBind_bounded (F.rep_bd sc cx r.2.2 aRoot hRoot d.1) fun _ =>
          jcLaterChainOC_bounded _ _ _ _ _ _

/-- The old model's terminal is the special case: `FirstOC.ofPure f` gives `TermRep.jcTermTowerOC`'s run. -/
theorem FirstOC.ofPure_term (G : QB L → Dig) (tags : Role → MTag) (cfg : BlockCfg) (f : SrcC → FirstBlock FP)
    (sc : SrcC) (outer : Tr) (aRoot hRoot : Dig) (va vh : List Fp2) (bytes : List UInt8) :
    (jcTermTowerOCH tags cfg (FirstOC.ofPure (L := L) f) sc outer aRoot hRoot va vh bytes).run G
      = (jcTermTowerOC tags cfg (f sc) outer aRoot hRoot va vh bytes).run G := by
  rw [jcTermTowerOCH_run, jcTermTowerOC_run]
  rfl

/-! ## 4. The terminal part and its premise at the oracle-indexed first rung -/

section Term

/-- The terminal part's budget. -/
def jcTermBH (cfg : BlockCfg) (F : FirstOC L SrcC FP) (nB : ℕ → ℕ) (j : ℕ) : ℕ :=
  F.qd + 12 + nB j + F.qr + jcChainB cfg.later

/-- **Block `j`'s terminal part at the oracle-indexed first rung** (`TermRep.jcTermOC`'s cap). -/
def jcTermOCH (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOC L SrcC FP) (nB : ℕ → ℕ) (j : ℕ)
    (fr : Core × Option (List UInt8)) (sc : SrcC × List Fp2 × List Fp2) (tM : Tr) : OC (QB L) Dig Tr :=
  if sc.2.1.length + sc.2.2.length ≤ nB j then
    (jcTermTowerOCH tags cfg F sc.1 tM fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 (fr.2.getD [])).bind fun o =>
      .ret (o.getD tM)
  else .ret tM

theorem jcTermOCH_bounded (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOC L SrcC FP) (nB : ℕ → ℕ) (j : ℕ)
    (fr : Core × Option (List UInt8)) (sc : SrcC × List Fp2 × List Fp2) (tM : Tr) :
    (jcTermOCH tags cfg F nB j fr sc tM).Bounded (jcTermBH cfg F nB j) := by
  unfold jcTermOCH jcTermBH
  split_ifs with hv
  · refine OC.Bounded.mono (OC.Bounded.bind (jcTermTowerOCH_bounded tags cfg F sc.1 tM fr.1.aRoot
      fr.1.hRoot sc.2.1 sc.2.2 (fr.2.getD [])) fun o => jcRetB _) ?_
    omega
  · trivial

variable {Bytes InSeg OutSeg Blk WideClaims JointProof : Type}

/-- **The terminal part's premise at the oracle-indexed first rung** (`BlkRep.JcTermRep` with the run's tower at
`F.fH (liftH G)`). -/
def JcTermRepH (R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (J : ℕ → JParams SrcC FP) (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOC L SrcC FP)
    (termOC : ℕ → Core × Option (List UInt8) → SrcC × List Fp2 × List Fp2 → Tr → OC (QB L) Dig Tr) : Prop :=
  ∀ (G : QB L → Dig) (s : List Bytes) (b : Dig) (j : ℕ), j < ZK60.J.blocks → ∀ (tr : Tr) (c : Census) (tr' : Tr)
    (c' : Census) (Bk : BlockRun (R G) (jBlockSteps (liftH G) J) (jBlockTower (liftH G) tags cfg (F.fH (liftH G))) s b
      j tr c tr' c'),
    (termOC j Bk.fr Bk.sc Bk.tM).run G = (jTowerTerm (liftH G) tags cfg (F.fH (liftH G) Bk.sc.1) Bk.tM Bk.fr.1.aRoot
      Bk.fr.1.hRoot Bk.sc.2.1 Bk.sc.2.2 Bk.proof).getD Bk.tM

/-- **The cap at the oracle-indexed first rung** (`BlkRep.JcLenRep`). -/
def JcLenRepH (R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (J : ℕ → JParams SrcC FP) (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOC L SrcC FP) (mS : ℕ → ℕ)
    (nB : ℕ → ℕ) : Prop :=
  ∀ (G : QB L → Dig) (s : List Bytes) (b : Dig) (j : ℕ), j < ZK60.J.blocks → ∀ (tr : Tr) (c : Census) (tr' : Tr)
    (c' : Census) (Bk : BlockRun (R G) (jBlockSteps (liftH G) J) (jBlockTower (liftH G) tags cfg (F.fH (liftH G))) s b
      j tr c tr' c'),
    (jBlkOps (liftH G) J tags cfg (F.fH (liftH G)) mS Bk).length ≤ nB j

/-- **THE TERMINAL PART MEETS `JcTermRepH`** from the cap alone (as `TermRep.jcTermRep`). -/
theorem jcTermRepH (R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (J : ℕ → JParams SrcC FP) (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOC L SrcC FP) (mS : ℕ → ℕ)
    (nB : ℕ → ℕ) (hnB : JcLenRepH R J tags cfg F mS nB) :
    JcTermRepH R J tags cfg F (jcTermOCH tags cfg F nB) := by
  intro G s b j hj tr c tr' c' Bk
  have hlen := hnB G s b j hj tr c tr' c' Bk
  have hv : Bk.sc.2.1.length + Bk.sc.2.2.length ≤ nB j := by
    simp only [jBlkOps, List.length_append, jTowerOps_length] at hlen
    omega
  have hproof : Bk.fr.2 = some Bk.proof := by
    have h1 := Bk.htd
    simp only [jBlockSteps] at h1
    exact h1
  rw [jcTermOCH, ite_eq_left_of_eq_true _ _ (eq_true hv), OC.run_bind, jcTermTowerOCH_run, jcRet_run, hproof,
    Option.getD_some]

end Term

/-! ## 5. Non-vacuity -/

section NonVac

/-- **Over the cap** (one A value, cap `0`), with the pure first rung of `ncJP`, the terminal part answers the incoming
transcript with no query. -/
theorem ncTermH_capped (cfg : BlockCfg) (fr : Core × Option (List UInt8)) (x : Fp2) (tM : Tr) (G : QB 256 → Dig) :
    (jcTermOCH (L := 256) (fun _ => MTag.legacy) cfg (FirstOC.ofPure (fun _ : Unit => ncJP.first ())) (fun _ => 0) 0
      fr ((), [x], []) tM).run G = tM
    ∧ (jcTermOCH (L := 256) (fun _ => MTag.legacy) cfg (FirstOC.ofPure (fun _ : Unit => ncJP.first ())) (fun _ => 0) 0
      fr ((), [x], []) tM).Bounded 0 := by
  have h : ¬ ([x].length + ([] : List Fp2).length ≤ 0) := by simp
  unfold jcTermOCH
  rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
  exact ⟨rfl, trivial⟩

/-- **Failure fixture**: a tower wire shorter than the 8-byte magic is refused with no query, whatever the first
decode (here one that would ask). -/
theorem ncDecTower_short (Gm : LaterGeo) (G : QB 256 → Dig) (q : QB 256) :
    (jcDecTowerOC (L := 256) (FP := Unit) Gm (fun _ => .ask q fun _ => .ret (some ())) [1, 2, 3]).run G = none
    ∧ (jcDecTowerOC (L := 256) (FP := Unit) Gm (fun _ => .ask q fun _ => .ret (some ())) [1, 2, 3]).Bounded 0 := by
  have h : rdTake 8 [1, 2, 3] = none := by
    simp [rdTake]
  unfold jcDecTowerOC
  rw [h]
  exact ⟨rfl, trivial⟩

/-- The component's non-vacuity (gate convention): over the cap the terminal part at a `FirstOC` answers the incoming
transcript with no query. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := BlockCfg × Fp2 × Tr
  premises _ := True
  honestAccepts x := (∀ G : QB 256 → Dig, (jcTermOCH (L := 256) (fun _ => MTag.legacy) x.1
      (FirstOC.ofPure (fun _ : Unit => ncJP.first ())) (fun _ => 0) 0 (ncCore, none) ((), [x.2.1], []) x.2.2).run G
      = x.2.2)
    ∧ (jcTermOCH (L := 256) (fun _ => MTag.legacy) x.1 (FirstOC.ofPure (fun _ : Unit => ncJP.first ())) (fun _ => 0)
      0 (ncCore, none) ((), [x.2.1], []) x.2.2).Bounded 0

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(ncJP.cfg, Fp2.zero, ⟨zeroDig, 0, none⟩), trivial, fun G => (ncTermH_capped _ _ _ _ G).1,
    (ncTermH_capped _ _ _ _ (fun _ => zeroDig)).2⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base
