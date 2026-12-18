/-
Route (b1), piece [D]: **the tower side at the deployed run** (`ZkSDAsm.TowSide` at exactly the type `ZkSDAsm.dPartA_of`
takes), with `good := jAccepts` through the `BPartA.hk` cast.

* `castV h v`: an answer vector over `Fin n` read over `Fin m` (`h : n = m`); `vJ B W v := castV (B.hk W) v`;
* **`jReadersAt`**: the joint readers (`ZkSDSide.JointReaders`): `good := jAccepts .. (vJ B W v)`, `u := extend ..`,
  `Sel := ZkSDSelMap.selOf ..`, `hsel := ZkSDSelMap.selOf_ok ..`, `msg := ZkSDMsg.jointMsgOf ..`,
  `hmsg := ZkSDMsg.msgOf_length ..`;
* **`bdAt`**: block `k`'s draw record `blkDrawsAt k (extend ..) (blkBase k) (tA S) (tH S)` at the answer-read block
  selection `S := ZkSDBSel.blkSelOf ..`;
* **`bkAt`**: block `k`'s census, `BlkCensus.pick (jAccepts ..)` of `blkCensusOf` with `BlkSelOk` from
  `ZkSDBSel.blkSelOf_ok`, the data readers `ZkSDBDat.dAOf` / `dHOf` (at block `k`'s draws `blkBgaAt`) and `hBal`
  from `ZkSDBDat.hBal_at`;
* **`towSideAt B hdom hsh hx0 : TowSide (fun W => Fin (B.FM W).k → Dig) (AdmissibleFor R)`**
  (`TowSide.ofReaders jReadersAt bdAt bkAt`); `towSideAt_jdOf`, `towSideAt_bdOf` (rfl), `towSideAt_J_pos`,
  `towSideAt_Bk_pos` (on `jAccepts` the actual censuses), `towSideAt_J_neg`, `towSideAt_Bk_neg` (idle elsewhere).

Its only inputs are the deployed statement's public data (`R`, its validity facts, `cfg`, `dBase`, the tower shapes),
the piece-[B] input `B`, the public length facts `hdom` / `hsh` and an admissible input's existence `hx0`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `castV` along `rfl` is the identity on a two-point answer vector;
failure control: the vector differs from its swap.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDBDat
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDSide
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDMsg
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDAsm

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSDTowAt

open ZK60 ZK60.Exec ZK60.J
open ZK60.ProtocolClassify (abLabShape)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.PrvParams (BlkTowerDraws prvBlkRung prvBlkTail)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput)
open ZK60.Lib.SegmentRun.JPrivacy.B1ShapeIndep (jAccepts)
open ZK60.Lib.SegmentRun.JPrivacy.Schedule (jZKShape)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSAInst (BPartA)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDTow (BlkCensus)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDAsm (TowSide)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDSide (JointReaders)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDRead (blkDrawsAt blkBase)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDBCen (tA tH blkCensusOf)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDSelMap (selOf selOf_ok)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDBSel (blkSelOf blkSelOf_ok)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDBDat (dAOf dHOf blkBgaAt hBal_at)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDMsg (jointMsgOf msgOf_length)

/-- An answer vector over `Fin n` read over `Fin m`. -/
def castV {n m : ℕ} (h : n = m) (v : Fin n → Dig) : Fin m → Dig := fun i => v (Fin.cast h.symm i)

section At

variable {Hdr PB Θ : Type} {Lq : ℕ} {hL20 : 2 ^ 20 ≤ Lq}
  {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hWeights : ∀ b ∈ R.blks, b.pub.Valid}
  {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Θ R}
  {dBase : ShieldSample.Draws}
  {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- The piece-[B] model's answer vector as `jAccepts` reads it (`BPartA.hk`). -/
def vJ (B : BPartA (Hdr := Hdr) (PB := PB) (Θ := Θ) Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
    (W : Unit) (v : Fin (B.FM W).k → Dig) : Fin jZKShape.pts → Dig :=
  castV (B.hk W) v

/-- **The joint readers at the deployed run.** -/
noncomputable def jReadersAt
    (B : BPartA (Hdr := Hdr) (PB := PB) (Θ := Θ) Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
    (hdom : (startMsg cfg.domain).length ≤ Lq)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq) (hx0 : Nonempty (JAdmInput R)) :
    JointReaders (fun W => Fin (B.FM W).k → Dig) (AdmissibleFor R) where
  good W v := jAccepts Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB (vJ B W v)
  u W v := extend (vJ B W v)
  Sel W v := selOf cfg hx0 (vJ B W v)
  hsel W v h := selOf_ok Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 (vJ B W v) h
  msg := jointMsgOf R hR hWeights hIn
  hmsg := msgOf_length R hR hWeights hIn

/-- **Block `k`'s draw record at the deployed run.** -/
noncomputable def bdAt
    (B : BPartA (Hdr := Hdr) (PB := PB) (Θ := Θ) Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
    (hx0 : Nonempty (JAdmInput R)) (W : Unit) (v : Fin (B.FM W).k → Dig) (k : Fin blocks) : BlkTowerDraws :=
  blkDrawsAt k (extend (vJ B W v)) (blkBase k) (tA (blkSelOf cfg hx0 (vJ B W v) k))
    (tH (blkSelOf cfg hx0 (vJ B W v) k))

/-- **Block `k`'s census at the deployed run**: the actual census on `jAccepts`, the idle one elsewhere. -/
noncomputable def bkAt
    (B : BPartA (Hdr := Hdr) (PB := PB) (Θ := Θ) Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
    (hdom : (startMsg cfg.domain).length ≤ Lq)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq) (hx0 : Nonempty (JAdmInput R))
    (W : Unit) (v : Fin (B.FM W).k → Dig) (verdict : ℕ) (k : Fin blocks) :
    BlkCensus (AdmissibleFor R verdict) (prvBlkRung (bdAt B hx0 W v k)) (prvBlkTail (bdAt B hx0 W v k)) :=
  BlkCensus.pick (jAccepts Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB (vJ B W v)) fun h =>
    blkCensusOf k (extend (vJ B W v)) (blkBase k) (blkSelOf cfg hx0 (vJ B W v) k)
      (blkSelOf_ok Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 (vJ B W v) h k)
      (dAOf R hR hWeights hIn hOut cfg dBase rJ tJ rB tB k verdict)
      (dHOf R hR hWeights hIn hOut cfg dBase rJ tJ rB tB k (blkBgaAt (extend (vJ B W v)) k) verdict)
      (hBal_at R hR hWeights hIn hOut cfg dBase rJ tJ rB tB hx0 (vJ B W v) k (blkBgaAt (extend (vJ B W v)) k)
        verdict)

/-- **The tower side at the deployed run**, at exactly `ZkSDAsm.dPartA_of`'s tower-side type. -/
noncomputable def towSideAt
    (B : BPartA (Hdr := Hdr) (PB := PB) (Θ := Θ) Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
    (hdom : (startMsg cfg.domain).length ≤ Lq)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq) (hx0 : Nonempty (JAdmInput R)) :
    TowSide (fun W => Fin (B.FM W).k → Dig) (AdmissibleFor R) :=
  ZkSDSide.TowSide.ofReaders (jReadersAt B hdom hsh hx0) (bdAt B hx0) (bkAt B hdom hsh hx0)

variable (B : BPartA (Hdr := Hdr) (PB := PB) (Θ := Θ) Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
  (hdom : (startMsg cfg.domain).length ≤ Lq)
  (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq) (hx0 : Nonempty (JAdmInput R))

theorem towSideAt_jdOf (W : Unit) (v : Fin (B.FM W).k → Dig) :
    (towSideAt B hdom hsh hx0).jdOf W v =
      ZkSDRead.jointDrawsAt (extend (vJ B W v)) ZkSDRead.jointBase (ZkSDJCen.jTerms (selOf cfg hx0 (vJ B W v))) :=
  rfl

theorem towSideAt_bdOf (W : Unit) (v : Fin (B.FM W).k → Dig) (k : Fin blocks) :
    (towSideAt B hdom hsh hx0).bdOf W v k = bdAt B hx0 W v k := rfl

/-- On `jAccepts`, the joint census is the actual one (stated through the readers' fields: `u = extend (vJ ..)`,
`Sel = selOf ..`, `hsel = selOf_ok ..`, `msg = jointMsgOf ..`). -/
theorem towSideAt_J_pos (W : Unit) (v : Fin (B.FM W).k → Dig) (verdict : ℕ)
    (h : jAccepts Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB (vJ B W v)) :
    (towSideAt B hdom hsh hx0).J W v verdict =
      ZkSDJCen.jointCensusOf ((jReadersAt B hdom hsh hx0).u W v) ZkSDRead.jointBase
        ((jReadersAt B hdom hsh hx0).Sel W v) ((jReadersAt B hdom hsh hx0).hsel W v h)
        ((jReadersAt B hdom hsh hx0).msg verdict) ((jReadersAt B hdom hsh hx0).hmsg verdict) :=
  ZkSDSide.ofReaders_J_pos (jReadersAt B hdom hsh hx0) (bdAt B hx0) (bkAt B hdom hsh hx0) W v verdict h

/-- Off `jAccepts`, the joint census is the idle one. -/
theorem towSideAt_J_neg (W : Unit) (v : Fin (B.FM W).k → Dig) (verdict : ℕ)
    (h : ¬ jAccepts Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB (vJ B W v)) :
    (towSideAt B hdom hsh hx0).J W v verdict = ZkSDTow.JointCensus.idle :=
  ZkSDSide.ofReaders_J_neg (jReadersAt B hdom hsh hx0) (bdAt B hx0) (bkAt B hdom hsh hx0) W v verdict h

/-- On `jAccepts`, block `k`'s census is the actual one. -/
theorem towSideAt_Bk_pos (W : Unit) (v : Fin (B.FM W).k → Dig) (verdict : ℕ) (k : Fin blocks)
    (h : jAccepts Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB (vJ B W v)) :
    (towSideAt B hdom hsh hx0).Bk W v verdict k =
      blkCensusOf k (extend (vJ B W v)) (blkBase k) (blkSelOf cfg hx0 (vJ B W v) k)
        (blkSelOf_ok Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 (vJ B W v) h k)
        (dAOf R hR hWeights hIn hOut cfg dBase rJ tJ rB tB k verdict)
        (dHOf R hR hWeights hIn hOut cfg dBase rJ tJ rB tB k (blkBgaAt (extend (vJ B W v)) k) verdict)
        (hBal_at R hR hWeights hIn hOut cfg dBase rJ tJ rB tB hx0 (vJ B W v) k (blkBgaAt (extend (vJ B W v)) k)
          verdict) :=
  BlkCensus.pick_pos _ h

/-- Off `jAccepts`, block `k`'s census is the idle one. -/
theorem towSideAt_Bk_neg (W : Unit) (v : Fin (B.FM W).k → Dig) (verdict : ℕ) (k : Fin blocks)
    (h : ¬ jAccepts Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB (vJ B W v)) :
    (towSideAt B hdom hsh hx0).Bk W v verdict k = BlkCensus.idle :=
  BlkCensus.pick_neg _ h

end At

/-! ## Non-vacuity -/

/-- An all-ones digest. -/
def nvOnes : Dig := List.Vector.replicate 32 1

/-- A two-point answer vector with two different answers. -/
def nvV : Fin 2 → Dig := fun i => if i.val = 0 then zeroDig else nvOnes

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := nvV 0 ≠ nvV 1
  honestAccepts _ := castV (rfl : (2 : ℕ) = 2) nvV = nvV

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), show nvV 0 ≠ nvV 1 by decide, rfl⟩

/-- **Failure control**: the vector differs from its swap. -/
theorem nonVacuity_discriminates : castV (rfl : (2 : ℕ) = 2) nvV ≠ fun i => nvV (Fin.rev i) := by
  intro h
  have := congrFun h 0
  exact absurd this (by decide)

end ZK60.Lib.SegmentRun.JPrivacy.ZkSDTowAt
