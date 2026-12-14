/-
Profile J v2 (D109), the J7 bundle at S, the IO agreement, part 2: **the agreement on the pushed claims at canonical
challenges, its consequence `hEvalN` (`SlotEvalN` of the four-cut instance), and the IO half at the W16U1 program over
endpoint matrices laid out from J's matrix**.

`FourCut.PolyJ4.JcIOAgree` (v1's `hIO`, open under ruling (i), never discharged) quantifies over EVERY `rho`, `es`;
`SlotEvalN` reads the claims only at a canonical slot point (`rhoFull` canonical). The canonical twins:

* `JcClaimsAgreeC`, **`jcSlotEvalN_congrC`** (`SlotEvalN` transfers along an agreement at canonical challenges),
  **`jcHEval4_polySC`** (twin of `PolyJ4.jcHEval4_polyS`), `JcIOAgreeC`, **`jcAgree_withIO4C`** (twin of
  `PolyJ4.jcAgree_withIO4`);
* the program's endpoint tables: `cmCountS_zero_not`, `progU1_inpTab` / `progU1_outTab` (every `.inp` (`.out`) table
  of `progW16 (cfgU1 cnA cnM) ioIn ioOut` is `⟨cm, [(0, false)], 19, rhoC 0 19, ioIn (ioOut), 0⟩`, slot 21 (22));
  `slotClaimList_mem` (a pushed claim is a private table's `build_claim`);
* `ioSel`, `XE4S`, `rES`, `QES`: the endpoint matrices from J's matrix `xJ` at the fourth cut (`SBIa.ioMat` at site
  `2k + 1` / `2(k + 1)`, mask rows `ioIn` / `ioOut`);
* **`hIOC_U1`**: at any `P` running the W16U1 program with `0 < endpointLogN ≤ 19` and
  `2^(19 − endpointLogN) ≤ ioIn, ioOut`, `JcIOAgreeC U P jcsEv k (xJ c4 jr) (jcDof4R … (XE4S …) cu c4 jr rt)`.

Named premises (none carries a conclusion): the program equation `hdef`, the row-log bounds, the mask rows' floor
`2^(19 − endpointLogN) ≤ ioIn, ioOut` (a public-configuration fact: `130`, `128` at the deployed configuration). No
probability bound; the constant is untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SBIa`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBIa
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R
import ZK60Formal.RunBlkU1Spec
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBIb

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.Circuit (gP GF)
open ZK60.B6b.TowerExec (FirstBlock)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx (withIO4 xc4J)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R (JcRD jcDof4R jcD4R)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.PolyJ4 (JcClaimsAgree)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsEv)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBIa (ioMat claimSem_ioMat)
open ZK60.Exec.Block.Join.W16U1 (cfgU1)

/-! ## 1. Agreement at canonical challenges -/

section Agree

variable {K : Type} [Field K] [Algebra GF K]

/-- **Two claim semantics agree on every claim a defined slot pushes at canonical challenges.** -/
def JcClaimsAgreeC (P : BlockParams) (cs cs' : Cm → Block.ZClaim → K) : Prop :=
  ∀ (j : ℕ) (hist : Hist) (dr : List Fp2) (df : SlotDef), P.define j hist dr = .ok df →
    ∀ (rho es terms : List Fp2), (∀ x ∈ rho, x.Canon) → (∀ x ∈ es, x.Canon) →
      ∀ q ∈ slotClaimList P rho es terms df.tabs 0, cs q.1 q.2 = cs' q.1 q.2

/-- **`SlotEvalN` transfers along an agreement at canonical challenges** (it reads the claims at a canonical slot
point). -/
theorem jcSlotEvalN_congrC {U : K} {P : BlockParams} {cs cs' : Cm → Block.ZClaim → K}
    {ms : List (ℕ × List Fp2) → K}
    {f : (k : ℕ) → Seen → (Fin ((slotShape P k).1 + (slotShape P k).2.1) → K) → K}
    (hag : JcClaimsAgreeC P cs cs') (h : SlotEvalN U P cs' ms f) : SlotEvalN U P cs ms f := by
  intro core bga rs k r sp df vals rhoFull hsp hr hk hdf hrl hrc hsc hrho hes hvals htrue
  have hr1 : ∀ x ∈ r.rho, x.Canon := fun x hx => hrc x (by rw [hrho] at hx; exact List.mem_of_mem_take hx)
  have he1 : ∀ x ∈ r.es, x.Canon := fun x hx => hrc x (by rw [hes] at hx; exact List.mem_of_mem_drop hx)
  exact h core bga rs k r sp df vals rhoFull hsp hr hk hdf hrl hrc hsc hrho hes hvals
    (fun q hq => (hag k _ _ df hdf r.rho r.es sp.terms hr1 he1 q hq).symm.trans (htrue q hq))

variable {L : ℕ} {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} {SrcC FP : Type}
  {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

/-- **`JcBlk4N.hEval` with the table side `polyS` of a checked program, at an agreement at canonical challenges**
(twin of `PolyJ4.jcHEval4_polyS`). -/
theorem jcHEval4_polySC (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (bi : BlkInst4 K L SrcC FP S Lay)
    (R : Cuts3 L → RootsO → ℕ → ℕ → K) (Wd : ℕ)
    (Dof4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → CmData K bi.jp.P)
    (prog : List SlotS) (pubs : PubTabs)
    (hF4 : ∀ cu c4 jr rt, bi.F4 cu c4 jr rt = maskedF U (R cu rt) bi.jp.P (polyS U bi.jp.P (Dof4 cu c4 jr rt) prog pubs))
    (hlin : ∀ cu rt, MLin U (bi.msX cu rt) (R cu rt) Wd)
    (hN : ∀ j, j < bi.jp.P.geom.slots.length → 0 < (slotShape bi.jp.P j).1 + (slotShape bi.jp.P j).2.1
      ∧ ((slotShape bi.jp.P j).1 + (slotShape bi.jp.P j).2.1) * (slotShape bi.jp.P j).2.2 + 2 ≤ Wd)
    (hdef : bi.jp.P.define = defineS prog pubs)
    (hprog : progOKb (rowLog bi.jp.P) prog bi.jp.P.geom.slots = true)
    (hag : ∀ cu c4 jr rt, JcClaimsAgreeC bi.jp.P (bi.csX4 cu c4 jr rt) (fun cm z =>
      Link.claimSem U ((Dof4 cu c4 jr rt).rows cm) (rowLog bi.jp.P cm) ((Dof4 cu c4 jr rt).Q cm)
        ((Dof4 cu c4 jr rt).X cm) z)) :
    ∀ cu c4 jr rt, SlotEvalN U bi.jp.P (bi.csX4 cu c4 jr rt) (bi.msX cu rt) (bi.F4 cu c4 jr rt) :=
  FourCut.EvJ4.jcHEval4 U hU hbij bi R Wd (fun cu c4 jr rt => polyS U bi.jp.P (Dof4 cu c4 jr rt) prog pubs) hF4 hlin
    hN (fun cu c4 jr rt => jcSlotEvalN_congrC (hag cu c4 jr rt)
      (polyS_slotEvalN U hU bi.jp.P (Dof4 cu c4 jr rt) prog pubs _ (fun _ _ => rfl) hdef hprog))

/-- **The IO half at canonical challenges** (twin of `PolyJ4.JcIOAgree`). -/
def JcIOAgreeC (U : K) (P : BlockParams) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (k : ℕ) (X : ℕ → K) (D : CmData K P) :
    Prop :=
  ∀ (j : ℕ) (hist : Hist) (dr : List Fp2) (df : SlotDef), P.define j hist dr = .ok df →
    ∀ (rho es terms : List Fp2), (∀ x ∈ rho, x.Canon) → (∀ x ∈ es, x.Canon) →
      ∀ q ∈ slotClaimList P rho es terms df.tabs 0,
        (q.1 = .inp → ioSem U ev X (2 * k + 1) q.2
          = Link.claimSem U (D.rows .inp) (rowLog P .inp) (D.Q .inp) (D.X .inp) q.2)
        ∧ (q.1 = .out → ioSem U ev X (2 * (k + 1)) q.2
          = Link.claimSem U (D.rows .out) (rowLog P .out) (D.Q .out) (D.X .out) q.2)

/-- **The agreement at `csX4 = withIO4 …` at canonical challenges** (twin of `PolyJ4.jcAgree_withIO4`). -/
theorem jcAgree_withIO4C (U : K) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (k : ℕ) (bi : BlkInst4 K L SrcC FP S Lay)
    (csAH4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → Cm → Block.ZClaim → K)
    (Xc4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → ℕ → K)
    (hcs : bi.csX4 = withIO4 U ev k csAH4 Xc4)
    (Dof4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → CmData K bi.jp.P)
    (hAH : ∀ cu c4 jr rt z,
      csAH4 cu c4 jr rt .a z = Link.claimSem U ((Dof4 cu c4 jr rt).rows .a) (rowLog bi.jp.P .a)
          ((Dof4 cu c4 jr rt).Q .a) ((Dof4 cu c4 jr rt).X .a) z
      ∧ csAH4 cu c4 jr rt .h z = Link.claimSem U ((Dof4 cu c4 jr rt).rows .h) (rowLog bi.jp.P .h)
          ((Dof4 cu c4 jr rt).Q .h) ((Dof4 cu c4 jr rt).X .h) z)
    (hIO : ∀ cu c4 jr rt, JcIOAgreeC U bi.jp.P ev k (Xc4 cu c4 jr rt) (Dof4 cu c4 jr rt)) :
    ∀ cu c4 jr rt, JcClaimsAgreeC bi.jp.P (bi.csX4 cu c4 jr rt) (fun cm z =>
      Link.claimSem U ((Dof4 cu c4 jr rt).rows cm) (rowLog bi.jp.P cm) ((Dof4 cu c4 jr rt).Q cm)
        ((Dof4 cu c4 jr rt).X cm) z) := by
  intro cu c4 jr rt j hist dr df hdf rho es terms hr he q hq
  have hio := hIO cu c4 jr rt j hist dr df hdf rho es terms hr he q hq
  rw [hcs]
  obtain ⟨c, z⟩ := q
  cases c with
  | a => exact (hAH cu c4 jr rt z).1
  | h => exact (hAH cu c4 jr rt z).2
  | inp => exact hio.1 rfl
  | out => exact hio.2 rfl

end Agree

/-! ## 2. The program's endpoint tables -/

section Prog

/-- A table list with no `cm` table holds no private table on `cm`. -/
theorem cmCountS_zero_not (cm : Cm) : ∀ (ts : List TabS), cmCountS cm ts = 0 → ∀ p, TabS.priv p ∈ ts → p.cm ≠ cm
  | [], _, _, hp => absurd hp List.not_mem_nil
  | .priv q :: ts, h, p, hp => by
    simp only [cmCountS] at h
    rcases List.mem_cons.mp hp with e | e
    · cases e
      intro hc
      rw [ite_eq_left hc] at h
      omega
    · exact cmCountS_zero_not cm ts (by omega) p e
  | .eq _ _ :: ts, h, p, hp => by
    rcases List.mem_cons.mp hp with e | e
    · cases e
    · exact cmCountS_zero_not cm ts h p e
  | .pub _ :: ts, h, p, hp => by
    rcases List.mem_cons.mp hp with e | e
    · cases e
    · exact cmCountS_zero_not cm ts h p e

theorem getD_io_inp (j : ℕ) (hj : j ≠ 21) : (List.replicate 21 0 ++ [1, 0]).getD j 0 = 0 := by
  rcases Nat.lt_or_ge j 21 with h | h
  · exact ZK60.ProtocolClassify.getD_replicate_zero_append 21 [1, 0] j h
  · rcases Nat.lt_or_ge j 23 with h2 | h2
    · have : j = 22 := by omega
      subst this
      rfl
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
      rfl

theorem getD_io_out (j : ℕ) (hj : j ≠ 22) : (List.replicate 22 0 ++ [1]).getD j 0 = 0 := by
  rcases Nat.lt_or_ge j 22 with h | h
  · exact ZK60.ProtocolClassify.getD_replicate_zero_append 22 [1] j h
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
    rfl

/-- **Every `.inp` table of the W16U1 program is slot 21's endpoint table**, mask row `ioIn`. -/
theorem progU1_inpTab (cnA cnM ioIn ioOut j : ℕ) (p : PrivS)
    (hp : TabS.priv p ∈ ((DefW16.progW16 (cfgU1 cnA cnM) ioIn ioOut).getD j SlotS.empty).tabs) (hc : p.cm = .inp) :
    p = ⟨.inp, [(0, false)], 19, DefW16.rhoC 0 19, ioIn, 0⟩ := by
  by_cases hj : j = 21
  · subst hj
    obtain ⟨ak, hk', e⟩ := ZK60.Exec.Block.Join.W16U1.progW16_slot (cfgU1 cnA cnM) ioIn ioOut 21 (by norm_num)
    rw [e, ZK60.ProtocolClassify.rawSlot21_u1] at hp
    simp only [DefW16.numSlot, DefW16.numTabs, DefW16.setRow, List.mem_cons, List.not_mem_nil, or_false,
      reduceCtorEq, false_or, TabS.priv.injEq] at hp
    rcases hp with rfl | rfl
    · cases hc
    · rfl
  · have ei := getD_map_dflt (fun sl : SlotS => cmCountS .inp sl.tabs) SlotS.empty
      (DefW16.progW16 (cfgU1 cnA cnM) ioIn ioOut) j
    rw [ZK60.ProtocolClassify.progW16_shieldU1_cntInp] at ei
    have h0 : cmCountS .inp ((DefW16.progW16 (cfgU1 cnA cnM) ioIn ioOut).getD j SlotS.empty).tabs = 0 :=
      ei.symm.trans (getD_io_inp j hj)
    exact absurd hc (cmCountS_zero_not .inp _ h0 p hp)

/-- **Every `.out` table of the W16U1 program is slot 22's endpoint table**, mask row `ioOut`. -/
theorem progU1_outTab (cnA cnM ioIn ioOut j : ℕ) (p : PrivS)
    (hp : TabS.priv p ∈ ((DefW16.progW16 (cfgU1 cnA cnM) ioIn ioOut).getD j SlotS.empty).tabs) (hc : p.cm = .out) :
    p = ⟨.out, [(0, false)], 19, DefW16.rhoC 0 19, ioOut, 0⟩ := by
  by_cases hj : j = 22
  · subst hj
    obtain ⟨ak, hk', e⟩ := ZK60.Exec.Block.Join.W16U1.progW16_slot (cfgU1 cnA cnM) ioIn ioOut 22 (by norm_num)
    rw [e, ZK60.ProtocolClassify.rawSlot22_u1] at hp
    simp only [DefW16.numSlot, DefW16.numTabs, DefW16.setRow, List.mem_cons, List.not_mem_nil, or_false,
      reduceCtorEq, false_or, TabS.priv.injEq] at hp
    rcases hp with rfl | rfl
    · cases hc
    · rfl
  · have ei := getD_map_dflt (fun sl : SlotS => cmCountS .out sl.tabs) SlotS.empty
      (DefW16.progW16 (cfgU1 cnA cnM) ioIn ioOut) j
    rw [ZK60.ProtocolClassify.progW16_shieldU1_cntOut] at ei
    have h0 : cmCountS .out ((DefW16.progW16 (cfgU1 cnA cnM) ioIn ioOut).getD j SlotS.empty).tabs = 0 :=
      ei.symm.trans (getD_io_out j hj)
    exact absurd hc (cmCountS_zero_not .out _ h0 p hp)

/-- **A pushed claim is a private table's `build_claim`.** -/
theorem slotClaimList_mem (P : BlockParams) (rho es terms : List Fp2) : ∀ (ts : List Tab) (n : ℕ),
    ∀ q ∈ slotClaimList P rho es terms ts n, ∃ p m, Tab.priv p ∈ ts
      ∧ q = (p.cm, buildClaim P p (claimPoint p rho) (oneMinusProd es) (maskCoef es p.extRound) (terms.getD m Fp2.zero))
  | [], _, q, hq => by simp [slotClaimList] at hq
  | .priv p :: ts, n, q, hq => by
    simp only [slotClaimList, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact ⟨p, n, List.mem_cons_self, rfl⟩
    · obtain ⟨p', m, hp', e⟩ := slotClaimList_mem P rho es terms ts (n + 1) q hq
      exact ⟨p', m, List.mem_cons_of_mem _ hp', e⟩
  | .eq _ _ :: ts, n, q, hq => by
    obtain ⟨p', m, hp', e⟩ := slotClaimList_mem P rho es terms ts n q hq
    exact ⟨p', m, List.mem_cons_of_mem _ hp', e⟩
  | .pub _ :: ts, n, q, hq => by
    obtain ⟨p', m, hp', e⟩ := slotClaimList_mem P rho es terms ts n q hq
    exact ⟨p', m, List.mem_cons_of_mem _ hp', e⟩

/-- A defined slot's private table is the program's table, evaluated. -/
theorem defineS_priv {prog : List SlotS} {pubs : PubTabs} {j : ℕ} {hist : Hist} {dr : List Fp2} {df : SlotDef}
    (h : defineS prog pubs j hist dr = .ok df) (p : Priv) (hp : Tab.priv p ∈ df.tabs) :
    ∃ ps, TabS.priv ps ∈ (prog.getD j SlotS.empty).tabs ∧ p = ps.eval (Sym.eval hist j dr) := by
  obtain ⟨-, rfl⟩ := defineS_ok h
  obtain ⟨t, ht, e⟩ := List.mem_map.mp hp
  cases t with
  | eq _ _ => cases e
  | pub _ => cases e
  | priv ps => exact ⟨ps, ht, (Tab.priv.inj e).symm⟩

end Prog

/-! ## 3. The endpoint matrices from J's matrix, and the IO half -/

section IO

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}

/-- The endpoint matrices' entries: `.inp` laid out at site `2k + 1` (mask row `ioIn`), `.out` at site `2(k + 1)`
(mask row `ioOut`). -/
def ioSel (X : ℕ → K) (k ioIn ioOut : ℕ) (P : BlockParams) : Cm → ℕ → ℕ → K
  | .inp, i, t => ioMat X (2 * k + 1) ioIn (rowLog P .inp) i t
  | .out, i, t => ioMat X (2 * (k + 1)) ioOut (rowLog P .out) i t
  | _, _, _ => 0

/-- **The endpoint matrices from J's matrix `xJ` at the fourth cut.** -/
def XE4S (P : BlockParams) (rE QE : Cm → ℕ) (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    (k ioIn ioOut : ℕ) :
    List (QB L × Dig) → Option (List UInt8) → Cuts3 L → RootsO → (cm : Cm) → Fin (rE cm)
      → Fin (2 ^ rowLog P cm + QE cm) → K :=
  fun c4 jr _ _ cm i t => ioSel (xJ c4 jr) k ioIn ioOut P cm i.val t.val

/-- The endpoint matrices' rows: the data rows and the mask pair. -/
def rES (ioIn ioOut : ℕ) : Cm → ℕ
  | .inp => ioIn + 2
  | .out => ioOut + 2
  | _ => 0

/-- The endpoint matrices' pads: none. -/
def QES : Cm → ℕ := fun _ => 0

/-- **THE IO HALF AT THE W16U1 PROGRAM** over the endpoint matrices `XE4S` laid out from J's matrix: at canonical
challenges, every pushed `.inp` (`.out`) claim's `ioSem` at site `2k + 1` (`2(k + 1)`) of `xJ c4 jr` under `jcsEv` is
`claimSem` of the family's `.inp` (`.out`) matrix. -/
theorem hIOC_U1 {kr : ℕ} {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] (U : K)
    (hU : U ^ 2 = algebraMap GF K 7) (P : BlockParams) (hlc : P.logCols = 14) (RD : JcRD L kr μ ι)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (k cnA cnM ioIn ioOut : ℕ) (pubs : PubTabs)
    (hdef : P.define = defineS (DefW16.progW16 (cfgU1 cnA cnM) ioIn ioOut) pubs)
    (hep0 : 0 < P.endpointLogN) (hep : P.endpointLogN ≤ 19)
    (hin : 2 ^ (19 - P.endpointLogN) ≤ ioIn) (hout : 2 ^ (19 - P.endpointLogN) ≤ ioOut) :
    ∀ cu c4 jr rt, JcIOAgreeC U P jcsEv k (xJ c4 jr)
      (jcDof4R P hlc RD (rES ioIn ioOut) QES (XE4S P (rES ioIn ioOut) QES xJ k ioIn ioOut) cu c4 jr rt) := by
  intro cu c4 jr rt j hist dr df hdf rho es terms hr he q hq
  obtain ⟨p, m, hp, rfl⟩ := slotClaimList_mem P rho es terms df.tabs 0 q hq
  rw [hdef] at hdf
  obtain ⟨ps, hps, rfl⟩ := defineS_priv hdf p hp
  have hpt : ∀ (mr : ℕ) (cm : Cm), (claimPoint (PrivS.eval (Sym.eval hist j dr)
        ⟨cm, [(0, false)], 19, DefW16.rhoC 0 19, mr, 0⟩) rho).length = 19
      ∧ ∀ a ∈ claimPoint (PrivS.eval (Sym.eval hist j dr) ⟨cm, [(0, false)], 19, DefW16.rhoC 0 19, mr, 0⟩) rho,
        a.Canon := by
    intro mr cm
    refine ⟨by simp [claimPoint, PrivS.eval, DefW16.rhoC], fun a ha => ?_⟩
    simp only [claimPoint, PrivS.eval, DefW16.rhoC, List.map_map, List.mem_map] at ha
    obtain ⟨i, -, rfl⟩ := ha
    exact Fp2.canon_getD hr i
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · have e := progU1_inpTab cnA cnM ioIn ioOut j ps hps hc
    subst e
    obtain ⟨hl, hc'⟩ := hpt ioIn .inp
    exact (claimSem_ioMat U hU P _ .inp hep0 hep (xJ c4 jr) (2 * k + 1) ioIn hin (le_refl _) (fun _ _ => rfl) _ 0 _
      hl hc' _ _ _).symm
  · have e := progU1_outTab cnA cnM ioIn ioOut j ps hps hc
    subst e
    obtain ⟨hl, hc'⟩ := hpt ioOut .out
    exact (claimSem_ioMat U hU P _ .out hep0 hep (xJ c4 jr) (2 * (k + 1)) ioOut hout (le_refl _) (fun _ _ => rfl) _ 0
      _ hl hc' _ _ _).symm

end IO

/-! ## Non-vacuity -/

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SBIa.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SBIa.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBIb
