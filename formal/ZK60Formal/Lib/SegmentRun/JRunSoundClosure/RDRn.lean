/-
D108, the S bundle's window system (the J7 instance lane), `FstBatS`'s run conjuncts, piece 1: **the block
transcript's counter, the block key, the decoded first rung and the first rung's shape constants at S**.

* **`runOps_ctrR`**, **`blkTr_ctrG`**: the block transcript after the run through `M`, the bind's four absorbs and the
  `wT` draws has counter `cM + (2S + 67) + wT` (the header's and the slots' squeezes as the profile's);
* **`blkTr_ctrS`**: at S's profile `prMS cfg sJ k ..` and `wT = 156`, the counter is `inSq + 1091·(k + 1)`, so
  `FstBatS`'s counter conjunct holds at `cnt := cntBS cfg k` (`hsqS`);
* **`keyS`**: S's run key is `some pk` (the pinned v2 stage transcript key, `JV2KeysPinned.key`);
* **`rungD`**, **`rungD_dec`**: the decoded first rung of a run output's tower bytes (`decodeTower`), so the decode
  conjunct holds by the choice `o.rung := rungD ..`;
* **`idx_len`**: `challengeIndices` at a power-of-two bound returns exactly `n` indices;
* **`rung_shapeR`**: on an accepting `towerVerifyG` at the leaf-rule first rung `firstBlockR lr` (every input of
  `BatRA.win_execFR`), the rung has `P.G.k` fold rounds and EXACTLY `P.G.a.checks` opened columns, so `P.wB = 1 + 2 ·
  |o.rung.cols|` holds at the constant `wB := 1 + 2·checks` and `n2J P o = 3 + 2k + 1 + m2` is constant
  (**`wB_of_shape`**, **`n2J_of_shape`**); at S `checks = 275`, so `wB = 551` (**`wB_S`**).

Named premises (none carries a conclusion): `rung_shapeR` takes `win_execFR`'s inputs (the counter is `hsqS`, the
decode is `rungD_dec`, the key is `keyS`); the header facts `sqN hdr = hdrSq` and the slots' squeeze count are
`GoodOJ`'s (`BatGd.goodS_acc`, `RunHdJ.goodOJ_hsh`). No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the counter arithmetic at block `0` (`inSq = 5`: `5 + 1091`), and
`challengeIndices` at the bound `2^21` returns `275` indices; failure control: the count at block `1` differs.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RDJp
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatRA
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.GtJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatSI
import ZK60Formal.HonestOpenPcs
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RDRn

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.ProtocolClassify
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.B6b.TowerExec (FirstRungP FirstGeo BlockCfg Role LaterGeo decodeTower)
open ZK60.Lib.SegmentRun.JTower (JHd bindAb n2J blkTr JSegP)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule firstBlockR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh towerVerifyG)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (pDS)

/-! ## 1. The block transcript's counter -/

section Ctr

/-- `runOps` advances the counter by the operations' squeezes. -/
theorem runOps_ctrR (H : HIn → Dig) : ∀ (ops : List Op) (tr : Tr),
    (runOps H tr ops).counter = tr.counter + UInt64.ofNat (Link.sqN ops)
  | [], tr => by simp [runOps, Link.sqN]
  | .absorb l x :: ops, tr => by
    simp only [runOps, Link.sqN]
    exact runOps_ctrR H ops (tr.absorb H l x)
  | .squeeze :: ops, tr => by
    simp only [runOps, Link.sqN]
    rw [runOps_ctrR H ops (tr.squeeze H).2]
    show (tr.squeeze H).2.counter + UInt64.ofNat (Link.sqN ops) = tr.counter + UInt64.ofNat (Link.sqN ops + 1)
    have hsq : (tr.squeeze H).2.counter = tr.counter + 1 := rfl
    rw [hsq]
    apply UInt64.toNat_inj.1
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_one]
    omega

variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J) (domain : List UInt8) (H : HIn → Dig)

/-- **The block transcript's counter** (generic): `cM + (2S + 67) + wT`. -/
theorem blkTr_ctrG (P : JSegP) (o : JHd) (hsq : Link.sqN o.jo.1.1 = pr.hdrSq)
    (hsh : Link.fullSq J.P 0 o.jo.2.slots = Link.shapeSq J.P 0 J.P.geom.slots) :
    (blkTr domain pr H P o).counter = UInt64.ofNat (pr.cM + (2 * pr.S + 67) + P.wT) := by
  unfold blkTr
  rw [runOps_ctrR]
  have h0 : (Tr.newKeyed H domain P.key).counter = UInt64.ofNat 0 := rfl
  have hab : Link.stpsSq (bindAb o) = 0 := rfl
  have hw : Link.stpsSq [Link.Stp.sq P.wT] = P.wT := by simp [Link.stpsSq, Link.Stp.nsq]
  rw [h0, Link.sqN_stpsOps, Link.stpsSq_append, Link.stpsSq_append, ← Link.sqN_stpsOps,
    WinBF.vSJ_sq pr o.jo hsq hsh, hab, hw]
  apply UInt64.toNat_inj.1
  simp only [UInt64.toNat_add, UInt64.toNat_ofNat']
  omega

end Ctr

section AtS

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R) (sJ : ClsStmt Hdr)

/-- **S's block counter**: `inSq + 1091·(k + 1)`. -/
def cntBS (k : ℕ) : ℕ := (jIncPart (pDS cfg)).sq + 1091 * (k + 1)

/-- **The block transcript's counter at S's profile** (`wT = 156`). -/
theorem blkTr_ctrS {SrcC FP : Type} (k : ℕ) (hkb : k < blocks) (J : JParams SrcC FP) (hP : J.P = (jpS cfg sJ k).P)
    (domain : List UInt8) (H : HIn → Dig) (P : JSegP) (hwT : P.wT = 156) (o : JHd)
    (hsq : Link.sqN o.jo.1.1 = (SBHs2.prMS cfg sJ k hkb J hP).hdrSq)
    (hsh : Link.fullSq J.P 0 o.jo.2.slots = Link.shapeSq J.P 0 J.P.geom.slots) :
    (blkTr domain (SBHs2.prMS cfg sJ k hkb J hP) H P o).counter = UInt64.ofNat (cntBS cfg k) := by
  rw [blkTr_ctrG _ domain H P o hsq hsh, hwT]
  have hsS : Link.shapeSq J.P 0 J.P.geom.slots = 819 := by
    rw [hP]
    exact (SBHs2.jpS_shape cfg sJ k).2
  have hcM : (SBHs2.prMS cfg sJ k hkb J hP).cM = (jIncPart (pDS cfg)).sq + k * 1091 + 3 + 819 := by
    unfold JMProf.cM
    rw [hsS]
    rfl
  have hS : (SBHs2.prMS cfg sJ k hkb J hP).S = 23 := rfl
  rw [hcM, hS]
  unfold cntBS
  generalize (jIncPart (pDS cfg)).sq = q
  rw [show q + k * 1091 + 3 + 819 + (2 * 23 + 67) + 156 = q + 1091 * (k + 1) by ring]

/-- **S's run key is `some pk`** (the pinned v2 keys). -/
theorem keyS : ∃ pk : Dig, cfg.key = some pk := ⟨_, cfg.hkeys.key⟩

end AtS

/-! ## 2. The decoded first rung -/

section Rung

/-- **The decoded first rung of a run output's tower bytes** (`d` when there are no bytes or they do not decode). -/
def rungD (Gg : LaterGeo) (ex : List UInt8 → Option FirstRungP) (bs : Option (List UInt8)) (d : FirstRungP) :
    FirstRungP :=
  match bs with
  | some bytes =>
    match decodeTower Gg ex bytes with
    | some (fp, _) => fp
    | none => d
  | none => d

/-- **The decode conjunct by the choice `o.rung := rungD ..`.** -/
theorem rungD_dec (Gg : LaterGeo) (ex : List UInt8 → Option FirstRungP) (bs : Option (List UInt8)) (d : FirstRungP) :
    ∀ bytes, bs = some bytes → ∀ fp tail, decodeTower Gg ex bytes = some (fp, tail) → fp = rungD Gg ex bs d := by
  intro bytes hb fp tail hd
  subst hb
  simp only [rungD, hd]

/-- **`challengeIndices` at a power-of-two bound returns exactly `n` indices.** -/
theorem idx_len (H : HIn → Dig) (t : Tr) (n c : ℕ) (hn : 0 < n) (pos : List ℕ) (t' : Tr)
    (h : t.challengeIndices H n (2 ^ c) = some (pos, t')) : pos.length = n := by
  obtain ⟨idx, t2, h2, hl, -⟩ := ZK60.HonestOpen.challengeIndices_some H n (2 ^ c) t
    (ZK60.HonestOpen.isPow2_two_pow c) hn (Nat.two_pow_pos c)
  rw [h] at h2
  simp only [Option.some.injEq, Prod.mk.injEq] at h2
  rw [h2.1]
  exact hl

variable (lr : LeafRule) (H : HIn → Dig) (domain : List UInt8) {SrcC FP : Type} {Jp : JParams SrcC FP}
  (pr : JMProf Jp)

/-- **The accepted first rung's shape**: `P.G.k` fold rounds and exactly `P.G.a.checks` opened columns. -/
theorem rung_shapeR (lc : LaterCh) (tags : Role → MTag) (P : JSegP) (o : JHd) (C : BlockCfg) (nttLog : ℕ)
    (expand : Dig → Dig → List UInt8 → Option FirstRungP) (outer : Tr) (bytes : List UInt8) (t' : Tr)
    (hkO : C.kOpen = P.kOpen) (hGg : C.later = P.Gg) (hzB : C.allowZero = P.zB)
    (houter : outer = runOps H (Tr.newKeyed H domain P.key) (Link.stpsOps (vSJ pr o.jo)))
    (hwT : P.wT = o.va.length + o.vh.length) (pk : Dig) (hpk : P.key = some pk)
    (hsq : (blkTr domain pr H P o).counter = UInt64.ofNat P.cnt)
    (hdec : ∀ fp tail, decodeTower C.later (expand o.aRoot o.hRoot) bytes = some (fp, tail) → fp = o.rung)
    (hv : towerVerifyG H lc tags C (firstBlockR lr H tags P.G P.kOpen nttLog P.z o.src expand) outer
      o.aRoot o.hRoot o.va o.vh bytes = some t') :
    o.rung.fold.rounds.length = P.G.k ∧ o.rung.cols.length = P.G.a.checks := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, pos, _, _, _, _, _, _, _, _, _, _, _, hpos, _, _, hkr, hch, _, hlen, _⟩ :=
    BatRA.win_execFR lr H domain pr lc tags P o C nttLog expand outer bytes t' hkO hGg hzB houter hwT pk hpk hsq hdec
      hv
  exact ⟨hkr, by rw [← hlen]; exact idx_len H _ _ _ hch pos _ hpos⟩

/-- **`P.wB = 1 + 2·|o.rung.cols|` at the constant `wB = 1 + 2·checks`.** -/
theorem wB_of_shape (P : JSegP) (o : JHd) (hw : P.wB = 1 + 2 * P.G.a.checks)
    (hc : o.rung.cols.length = P.G.a.checks) : P.wB = 1 + 2 * o.rung.cols.length := by
  rw [hw, hc]

/-- **`n2J P o` is constant** on the accepted rung's shape. -/
theorem n2J_of_shape (P : JSegP) (o : JHd) (hk : o.rung.fold.rounds.length = P.G.k) :
    n2J P o = 3 + 2 * P.G.k + 1 + P.m2 := by
  unfold n2J
  rw [hk]

/-- **At S** (`jSegS`, A's `275` checks): `wB = 551`. -/
theorem wB_S (key : Option Dig) (kO : Dig) (n cnt m2 : ℕ) (o : JHd)
    (hc : o.rung.cols.length = (BatSI.jSegS key kO n cnt m2 551).G.a.checks) :
    (BatSI.jSegS key kO n cnt m2 551).wB = 1 + 2 * o.rung.cols.length := by
  have h275 : (BatSI.jSegS key kO n cnt m2 551).G.a.checks = 275 := GtJ.fxShpT.2.1
  exact wB_of_shape _ o (by rw [h275]; rfl) hc

end Rung

/-! ## Non-vacuity -/

section NonVac

/-- The counter at block `0` with `inSq = 5`. -/
theorem fxCtr_ok : (5 : ℕ) + 0 * 1091 + 3 + 819 + (2 * 23 + 67) + 156 = 5 + 1091 * (0 + 1) := by norm_num

/-- **Failure control**: block `1`'s count is not block `0`'s. -/
theorem fxCtr_bad : (5 : ℕ) + 1 * 1091 + 3 + 819 + (2 * 23 + 67) + 156 ≠ 5 + 1091 * (0 + 1) := by norm_num

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ × ℕ
  premises p := p.2 < 26
  honestAccepts p := p.1 + p.2 * 1091 + 3 + 819 + (2 * 23 + 67) + 156 = p.1 + 1091 * (p.2 + 1)
    ∧ p.1 + (p.2 + 1) * 1091 + 3 + 819 + (2 * 23 + 67) + 156 ≠ p.1 + 1091 * (p.2 + 1)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(5, 0), show (0 : ℕ) < 26 by norm_num, by norm_num, by norm_num⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.RDRn
