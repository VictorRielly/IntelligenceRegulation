/-
D102 step 7, lane J7 tower soundness, record item 2 (a') (session 18): **the running target the code reads is the
executable's fold target, in `K`.**

The first rung's reader (`rungRdCode`) runs the target `mask + ε·T`, then each fold round's `quadRound` of its message
at its point (`RungRd.tgt`). On J's instance the messages are the absorbed bytes (`M₂ := List UInt8`, `dec₂ := id`)
and the U-sum and fold-round decoders read `Fp2`s off them (`gMJ`, `gRJ`). Here:

* `gMJ`, `gRJ`, **`gMJ_fpB`**, **`gRJ_fpB`**: J's decoders return the absorbed values (canonical ones), in `K`;
* `canon_subJ`, **`advStep_toK`**: one `advance` step of the executable, read in `K`, is `quadRound`'s evaluation
  (`quadRound_eval`, `toK_add`/`toK_sub`/`toK_mul`, `hU : U^2 = 7`);
* **`foldRd_canon`** (an accepting fold run has canonical messages), **`foldRd_toK`** (the accepting final target in
  `K` is the `quadRound` fold of the messages at the outputs' `challenge_fp2`s, from a canonical start);
* **`tgt_rd`** (the code's running target on the head's reading `hdRd` is that fold from `(mask + ε·T)` in `K`);
* **`tgt_exec`**: on the executable's accepting fold rounds (`foldRounds` from `maskSum + ε·tgt`, `ε` the
  `challenge_fp2` of `ε`'s output), the code's running target at `T := tgt.toK U` on the head's reading with
  `foldDigs` IS the executable's final target `ptarget.toK U`.

No probability bound, no new premise (`hU` is the field reading's defining equation, as in `ExecField`). Witness
`nonVacuity`: J's fold-round decoder reads the second coefficient off the bytes of `[0, 1]` (it is `1`, and the first
is not).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.RdExec

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTower

open ZK60.Sound
open ZK60.Exec
open ZK60.Circuit (GF gP)
open ZK60.B6b.TowerExec (foldRounds canon dbl canon_iff canon_add)

section Tgt

variable {K : Type} [Field K] [Algebra GF K] (U : K)

/-- **J's U-sum decoder**: the first `Fp2` of the absorbed bytes, in `K`. -/
def gMJ (b : List UInt8) : K := (Fp2.fromBytes b).toK U

/-- **J's fold-round decoder**: the two coefficients of the absorbed bytes, in `K`. -/
def gRJ (b : List UInt8) : K × K := ((Fp2.fromBytes b).toK U, (Fp2.fromBytes (b.drop 16)).toK U)

theorem gMJ_fpB (x : Fp2) (hx : x.Canon) : gMJ U (fpB [x]) = x.toK U := by
  unfold gMJ fpB
  rw [List.flatMap_cons, List.flatMap_nil, List.append_nil, Fp2.fromBytes_toBytes x hx]

theorem gRJ_fpB (a b : Fp2) (ha : a.Canon) (hb : b.Canon) : gRJ U (fpB [a, b]) = (a.toK U, b.toK U) := by
  unfold gRJ fpB
  rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    Fp2.fromBytes_append _ _ (Fp2.toBytes_length a), Fp2.fromBytes_toBytes a ha,
    List.drop_left' (Fp2.toBytes_length a), Fp2.fromBytes_toBytes b hb]

theorem canon_subJ (a b : Fp2) (ha : a.Canon) (hb : b.Canon) : (a.sub b).Canon :=
  ⟨Fp.sub_canon _ _ ha.1 hb.1, Fp.sub_canon _ _ ha.2 hb.2⟩

/-- **An accepting fold run has canonical messages.** -/
theorem foldRd_canon : ∀ (ms : List (Fp2 × Fp2)) (ds : List Dig) (pt : List Fp2) (tg : Fp2)
    (r : List Fp2 × Fp2), foldRd ms ds pt tg = some r → ∀ m ∈ ms, m.1.Canon ∧ m.2.Canon
  | [], _, _, _, _, _ => fun _ hm => absurd hm (List.not_mem_nil)
  | _ :: _, [], _, _, _, h => by simp [foldRd] at h
  | m :: ms, d :: ds, pt, tg, r, h => by
    simp only [foldRd] at h
    split_ifs at h with h1 h2
    simp only [Bool.and_eq_true] at h1
    intro m' hm'
    rcases List.mem_cons.mp hm' with rfl | hm'
    · exact ⟨(canon_iff _).mp h1.1, (canon_iff _).mp h1.2⟩
    · exact foldRd_canon ms ds _ _ r h m' hm'

/-- The fold of the messages at the outputs' points, in `K` (`quadRound` per round). -/
noncomputable def qFold (ms : List (Fp2 × Fp2)) (ds : List Dig) (s : K) : K :=
  (ms.zip ds).foldl (fun s p => (ZK60.B6b.quadRound (p.1.1.toK U, p.1.2.toK U) s).eval ((challengeFp2Of p.2).toK U)) s

variable (hU : U ^ 2 = algebraMap GF K 7)
include hU

/-- **One `advance` step read in `K`** is `quadRound`'s evaluation at the point. -/
theorem advStep_toK (m : Fp2 × Fp2) (x tg : Fp2) (h1 : m.1.Canon) (h2 : m.2.Canon) (htg : tg.Canon) :
    (m.1.add (x.mul (((tg.sub (dbl m.1)).sub m.2).add (x.mul m.2)))).toK U
      = (ZK60.B6b.quadRound (m.1.toK U, m.2.toK U) (tg.toK U)).eval (x.toK U) := by
  have hd : (dbl m.1).Canon := canon_add _ _
  have hs1 : (tg.sub (dbl m.1)).Canon := canon_subJ _ _ htg hd
  have hs2 : ((tg.sub (dbl m.1)).sub m.2).Canon := canon_subJ _ _ hs1 h2
  rw [ZK60.B6b.quadRound_eval, Fp2.toK_add U _ _ h1 (Fp2.canon_mul _ _), Fp2.toK_mul U hU,
    Fp2.toK_add U _ _ hs2 (Fp2.canon_mul _ _), Fp2.toK_sub U _ _ hs1 h2, Fp2.toK_sub U _ _ htg hd,
    Fp2.toK_mul U hU, dbl, Fp2.toK_add U _ _ h1 h1]
  unfold ZK60.B6b.foldRoundAt
  ring

/-- **The accepting final target in `K` is the `quadRound` fold** of the messages at the outputs' points, from a
canonical start. -/
theorem foldRd_toK : ∀ (ms : List (Fp2 × Fp2)) (ds : List Dig) (pt pt' : List Fp2) (tg tg' : Fp2), tg.Canon →
    foldRd ms ds pt tg = some (pt', tg') → tg'.toK U = qFold U ms ds (tg.toK U)
  | [], _, pt, pt', tg, tg', _, h => by
    simp only [foldRd, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2, qFold, List.zip_nil_left, List.foldl_nil]
  | _ :: _, [], _, _, _, _, _, h => by simp [foldRd] at h
  | m :: ms, d :: ds, pt, pt', tg, tg', htg, h => by
    simp only [foldRd] at h
    split_ifs at h with h1 h2
    simp only [Bool.and_eq_true] at h1
    rw [foldRd_toK ms ds _ pt' _ tg' (canon_add _ _) h,
      advStep_toK U hU m (challengeFp2Of d) tg ((canon_iff _).mp h1.1) ((canon_iff _).mp h1.2) htg]
    rfl

variable (h kr t m2 : ℕ) (hnQ : t ≤ m2 * 4) {ν : Type} (gY : List UInt8 → ν → K)

/-- **The code's running target on the head's reading** (J's decoders) is the `quadRound` fold from `mask + ε·T`. -/
theorem tgt_rd [Fintype K] [DecidableEq K] (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (m0 : Fp2)
    (hm0 : m0.Canon) (d : Dig) (ms : List (Fp2 × Fp2)) (ds : List Dig) (w : List UInt8) (Dp : List Dig)
    (mb : List UInt8) (dB : List Dig) (hms : ms.length = kr) (hds : ds.length = kr)
    (hc : ∀ m ∈ ms, m.1.Canon ∧ m.2.Canon) (T : Fp2) :
    (ZK60.B6b.rungRdCode gP (Equiv.ofBijective _ hbij) h kr t m2 hnQ (gMJ U) (gRJ U) gY).tgt ZK60.B6b.quadRound
      (T.toK U) (dRd id (hdRd (fpB [m0]) d ms ds w Dp ++ [(mb, dB)]))
      = qFold U ms ds ((m0.add ((challengeFp2Of d).mul T)).toK U) := by
  unfold ZK60.B6b.RungRd.tgt
  rw [fents_rd U hbij h kr t m2 hnQ (gMJ U) (gRJ U) gY id (fpB [m0]) d ms ds w Dp mb dB hms hds,
    mask_rd U hbij h kr t m2 hnQ (gMJ U) (gRJ U) gY id (fpB [m0]) d ms ds w Dp mb dB,
    eps_rd U hbij h kr t m2 hnQ (gMJ U) (gRJ U) gY id (fpB [m0]) d ms ds w Dp mb dB, id, gMJ_fpB U m0 hm0,
    Fp2.toK_add U _ _ hm0 (Fp2.canon_mul _ _), Fp2.toK_mul U hU, qFold, dRd, fRd, List.map_map, List.foldl_map]
  refine List.foldl_ext _ _ _ (fun s p hp => ?_)
  obtain ⟨hc1, hc2⟩ := hc p.1 (List.of_mem_zip hp).1
  show (ZK60.B6b.quadRound (gRJ U (fpB [p.1.1, p.1.2])) s).eval
      (chalTheta gP (Equiv.ofBijective _ hbij) (vecOf dg0 1 [halves p.2])) = _
  rw [gRJ_fpB U _ _ hc1 hc2, challengeFp2Of_toK U hbij]
  rfl

/-- **On the executable's accepting fold rounds the code's running target is the executable's final target**: from
`maskSum + ε·tgt` (`ε` the `challenge_fp2` of its output `d`), the code's target at `T := tgt.toK U` on the head's
reading with `foldDigs` is `ptarget.toK U`. -/
theorem tgt_exec [Fintype K] [DecidableEq K] (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (H : HIn → Dig) (m0 : Fp2) (hm0 : canon m0 = true) (d : Dig) (ms : List (Fp2 × Fp2)) (hms : ms.length = kr)
    (t2 : Tr) (tgt : Fp2) (point : List Fp2) (ptarget : Fp2) (t2' : Tr) (c' : List Fp2)
    (hfr : foldRounds H ms [] (m0.add ((challengeFp2Of d).mul tgt)) t2 [] = some (point, ptarget, t2', c'))
    (w : List UInt8) (Dp : List Dig) (mb : List UInt8) (dB : List Dig) :
    (ZK60.B6b.rungRdCode gP (Equiv.ofBijective _ hbij) h kr t m2 hnQ (gMJ U) (gRJ U) gY).tgt ZK60.B6b.quadRound
      (tgt.toK U) (dRd id (hdRd (fpB [m0]) d ms (foldDigs H ms t2) w Dp ++ [(mb, dB)])) = ptarget.toK U := by
  have hrd : foldRd ms (foldDigs H ms t2) [] (m0.add ((challengeFp2Of d).mul tgt)) = some (point, ptarget) := by
    rw [← foldRounds_digs H ms [] _ t2 [], hfr]
    rfl
  rw [tgt_rd U hU h kr t m2 hnQ gY hbij m0 ((canon_iff _).mp hm0) d ms (foldDigs H ms t2) w Dp mb dB hms
      (by rw [foldDigs_length, hms]) (foldRd_canon ms _ [] _ _ hrd) tgt,
    foldRd_toK U hU ms _ [] point _ ptarget (canon_add _ _) hrd]

end Tgt

end ZK60.Lib.SegmentRun.JTower

namespace ZK60.Lib.SegmentRun.JTowerSound.RdTgt

open ZK60.Exec ZK60.Lib.SegmentRun.JTower

/-- The component's non-vacuity (gate convention): J's fold-round decoder reads its second coefficient off the
absorbed bytes of `[0, 1]` (bytes `16 …`): the value read there is `1`, and the value at the start is not `1`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := Fp2.one.Canon ∧ Fp2.zero.Canon
  honestAccepts _ := Fp2.fromBytes ((fpB [Fp2.zero, Fp2.one]).drop 16) = Fp2.one
    ∧ Fp2.fromBytes (fpB [Fp2.zero, Fp2.one]) ≠ Fp2.one

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨by decide, by decide⟩, by decide, by decide⟩

end ZK60.Lib.SegmentRun.JTowerSound.RdTgt
