/-
D102 step 7, lane J7 CLOSURE (profile J, `w16b6j-dev-v1`), the per-block replay R2b (part 2): **the block's source
part as an oracle computation, and `BlkRep.lean`'s premise `JcSrcRep` PROVED for it.**

`JcSrcRep` asks that, on every accepted block stage, the source part at the stage's frame and the transcript after
the `pb-run-*` absorbs return the stage's source claims `Bk.sc`. `Bk.sc` is `jSourceClaims` of the A and H claims the
block's slot loop `jSlotsLoop` accumulated (`BlockRun.hsc`); the loop runs from the transcript after J's sixteen root
operations with the three LogUp challenges `β`, `γ`, `α` squeezed after `absorb_source(A)` and `M`.

Here:
* `jcSlotStepX`, `jcJSlotStepX`: one slot (`slotStep`, `jSlotStep`) with the values it reads from the oracle
  SUPPLIED (`define`'s draws, the mask challenge, the sumcheck verdict, the transcript after `pb-term`); `jcSlotStep_eq`
  and `jcJSlotStep_eq`: the executable slot IS this function of its oracle reads, on every input (the sumcheck's
  claimed value `jcClaimed` is computed before the reads it does not need; on every branch where the code reaches
  the sumcheck it is the code's value).
* `jcSlotStepOC` (one slot by `draws s + 4 + 2·(n_s + e_s)` queries, `jcSlotB`), `jcSlotsLoopOC` (the slot loop,
  `jcSlotsB`), `jcSrcOC` (the source part: `absorb_source(A)` and `M` by `jcOpsN 7`, three squeezes, `absorb_source(H)`
  by `jcOpsN 6`, the slot loop, `jSourceClaims`; frames with more than `nB j` slots answer the default `d0` with no
  query), each with run EQUAL to the executable function under `liftH` (`jcSlotStepOC_run`, `jcSlotsLoopOC_run`) and
  its query budget (`jcSrcOC_bounded`: `16 + jcSlotsB (J j).P 0 (nB j)`).
* **`jcSrcRep`**: `JcSrcRep R J tags cfg first (jcSrcOC J nB d0)` from the cap `JcLenRep` alone (the cap bounds the
  slot count: every slot has at least four operations, `jcFullOps_length`).
* **`jcBlkRep_src`**: R2a's `jcBlkRep_of` with the source part discharged: `JcBlkRep` from `JcTermRep` (R2c) and the
  deterministic facts only.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `L = 256`, J's fixture block parameters (`BlkRep.ncJP`) and the
empty-slot core `Replay.ncCore`, the source part with cap `0` asks at most `16` queries and NOT `0`
(`ncSrcOC_not_bounded0`: the first `absorb_source(A)` absorb, of the 32-byte root, is asked); over the cap (a one-slot
core with cap `0`) it answers `d0` with no query (`ncSrcOC_capped`). The fixture exercises the computation and its
budget; `jcSrcRep` itself is quantified over accepted block stages (an inhabited `BlockRun` at installed J is the
concrete `bi` step's).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SlotRep
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SrcRep

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)

/-! ## 1. One slot as a function of its oracle reads -/

section Pure

theorem jcExB_err {ε α β : Type} (e : ε) (f : α → Except ε β) : ((Except.error e : Except ε α) >>= f) = .error e :=
  rfl

theorem jcExB_ok {ε α β : Type} (a : α) (f : α → Except ε β) : ((Except.ok a : Except ε α) >>= f) = f a := rfl

/-- The sumcheck's claimed value as `slotStep` computes it before the sumcheck (`hostedSum` on `define`'s hosted
list); zero on the branches where the code refuses before reaching the sumcheck. -/
def jcClaimed (P : BlockParams) (s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc) (dr : List Fp2) : Fp2 :=
  match P.define s hist dr with
  | .ok df =>
    match hostedSum acc.scalars sp.scalar df.hosted with
    | .ok c => c
    | .error _ => Fp2.zero
  | .error _ => Fp2.zero

/-- **`slotStep` with its oracle reads supplied**: `define`'s draws `dr`, the mask challenge `ct`, the sumcheck's
verdict `sv`, the transcript after `pb-term` `t6`. -/
def jcSlotStepX (P : BlockParams) (s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc) (dr : List Fp2 × Tr)
    (ct : Fp2 × Tr) (sv : Except ScErr (Fp2 × List Fp2) × Tr) (t6 : Tr) : Except String (SlotRec × Acc × Tr) := do
  let nd := slotShape P s
  let n := nd.1
  let df ← P.define s hist dr.1
  slotDefChecks P s acc df
  let nPriv := (df.tabs.filter Tab.isPriv).length
  let c := ct.1
  exGuard c.isZero "zero CFS mask challenge; discard attempt"
  exGuard (decide (sp.terms.length ≠ nPriv)) s!"private block: slot {s} terminal count"
  let claimed ← hostedSum acc.scalars sp.scalar df.hosted
  let fr ← scCheck s (P.name s) sv.1
  let fin := fr.1
  let rhoFull := fr.2
  let rho := rhoFull.take n
  let es := rhoFull.drop n
  let vals ← tabVals (oneMinusProd es) rho sp.terms df.tabs 0
  let gVal := (fin.sub (df.poly vals)).mul c.inv
  exGuard (es.any (fun x => x.isZero || decide (x = Fp2.one))) "degenerate terminal mask challenge; discard attempt"
  pure (⟨dr.1, c, sp.scalar, claimed, rho, es, sp.terms, fin⟩, slotAcc P s acc df c sp.scalar gVal rhoFull sp.terms, t6)

/-- The mask challenge `slotStep` reads: `pb-slot` after the draws, then one challenge. -/
def jcCt (H : HIn → Dig) (P : BlockParams) (s : ℕ) (t : Tr) : Fp2 × Tr :=
  ((t.challengeFp2Vec H (P.draws s)).2.absorbU64 H labPbSlot (UInt64.ofNat s)).challengeFp2 H

/-- The sumcheck verdict `slotStep` reads: `pb-scalar` after the mask challenge, then `scVerify` at `jcClaimed`. -/
def jcSv (H : HIn → Dig) (P : BlockParams) (s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc) (t : Tr) :
    Except ScErr (Fp2 × List Fp2) × Tr :=
  scVerify H (jcClaimed P s hist sp acc (t.challengeFp2Vec H (P.draws s)).1) (slotShape P s).2.2
    ((slotShape P s).1 + (slotShape P s).2.1) sp.rounds ((jcCt H P s t).2.absorbFp2 H labPbScalar [sp.scalar])

/-- **`slotStep` IS `jcSlotStepX` of its oracle reads**, on every input. -/
theorem jcSlotStep_eq (H : HIn → Dig) (P : BlockParams) (s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc) (t : Tr) :
    slotStep H P s hist sp acc t = jcSlotStepX P s hist sp acc (t.challengeFp2Vec H (P.draws s)) (jcCt H P s t)
      (jcSv H P s hist sp acc t) ((jcSv H P s hist sp acc t).2.absorbFp2 H labPbTerm sp.terms) := by
  unfold slotStep jcSlotStepX jcSv jcCt
  dsimp only
  cases hdf : P.define s hist (t.challengeFp2Vec H (P.draws s)).1 with
  | error e => simp only [jcExB_err]
  | ok df =>
    simp only [jcExB_ok]
    cases hh : hostedSum acc.scalars sp.scalar df.hosted with
    | error e => simp only [jcExB_err]
    | ok c =>
      have hc : jcClaimed P s hist sp acc (t.challengeFp2Vec H (P.draws s)).1 = c := by
        simp only [jcClaimed, hdf, hh]
      simp only [jcExB_ok, hc]

/-- The routing check with `define`'s draws supplied. -/
def jcRouteX (P : BlockParams) (k s : ℕ) (hist : Hist) (dr : List Fp2) : Except String Unit :=
  match selected k s with
  | some ln =>
    match P.define s hist dr with
    | .ok df => if routeOk ln df.tabs then .ok () else .error "joint boundary: unexpected block terminal layout"
    | .error e => .error e
  | none => .ok ()

theorem jcRoute_eq (H : HIn → Dig) (P : BlockParams) (k s : ℕ) (hist : Hist) (t : Tr) :
    routeCheck H P k s hist t = jcRouteX P k s hist (t.challengeFp2Vec H (P.draws s)).1 := rfl

/-- **`jSlotStep` with its oracle reads supplied.** -/
def jcJSlotStepX (P : BlockParams) (k s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc) (dr : List Fp2 × Tr)
    (ct : Fp2 × Tr) (sv : Except ScErr (Fp2 × List Fp2) × Tr) (t6 : Tr) :
    Except String (SlotRec × Acc × List (Lane × TermClaim) × Tr) := do
  jcRouteX P k s hist dr.1
  let (r, acc', t') ← jcSlotStepX P s hist sp acc dr ct sv t6
  let df ← P.define s hist r.draws
  let (cl, recs) ← jSlotClaims P (selected k s) r.rho r.es r.terms df.tabs 0 acc.claims []
  pure (r, { acc' with claims := cl }, recs, t')

/-- **`jSlotStep` IS `jcJSlotStepX` of its oracle reads**, on every input. -/
theorem jcJSlotStep_eq (H : HIn → Dig) (P : BlockParams) (k s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc)
    (t : Tr) :
    jSlotStep H P k s hist sp acc t = jcJSlotStepX P k s hist sp acc (t.challengeFp2Vec H (P.draws s))
      (jcCt H P s t) (jcSv H P s hist sp acc t) ((jcSv H P s hist sp acc t).2.absorbFp2 H labPbTerm sp.terms) := by
  unfold jSlotStep jcJSlotStepX
  rw [jcRoute_eq, jcSlotStep_eq]

end Pure

/-! ## 2. One slot and the slot loop as oracle computations -/

section OCs

variable {L : ℕ}

/-- **`sumcheck::verify` by `2·nRounds` queries** (the round count is checked first). -/
def jcScVerifyOC (claimed : Fp2) (degree nRounds : ℕ) (rounds : List (List Fp2)) (t : Tr) :
    OC (QB L) Dig (Except ScErr (Fp2 × List Fp2) × Tr) :=
  if rounds.length ≠ nRounds then .ret (.error (.rounds nRounds rounds.length), t)
  else jcScLoopOC degree 0 claimed [] rounds t

theorem jcScVerifyOC_run (G : QB L → Dig) (claimed : Fp2) (degree nRounds : ℕ) (rounds : List (List Fp2)) (t : Tr) :
    (jcScVerifyOC claimed degree nRounds rounds t).run G = scVerify (liftH G) claimed degree nRounds rounds t := by
  unfold jcScVerifyOC scVerify
  by_cases h : rounds.length ≠ nRounds
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h)]
    rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h), jcScLoopOC_run]

theorem jcScVerifyOC_bounded (claimed : Fp2) (degree nRounds : ℕ) (rounds : List (List Fp2)) (t : Tr) :
    (jcScVerifyOC (L := L) claimed degree nRounds rounds t).Bounded (2 * nRounds) := by
  unfold jcScVerifyOC
  by_cases h : rounds.length ≠ nRounds
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    trivial
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    have h' : rounds.length = nRounds := by omega
    rw [← h']
    exact jcScLoopOC_bounded degree 0 claimed [] rounds t

/-- **One J slot as an oracle computation**: the draws, `pb-slot`, the mask challenge, `pb-scalar`, the sumcheck,
`pb-term`, then `jcJSlotStepX`. -/
def jcSlotStepOC (P : BlockParams) (k s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc) (t : Tr) :
    OC (QB L) Dig (Except String (SlotRec × Acc × List (Lane × TermClaim) × Tr)) :=
  (jcChVecOC t (P.draws s)).bind fun dr =>
    (jcAbOC dr.2 labPbSlot (le64 (UInt64.ofNat s))).bind fun t2 =>
      (jcSqOC t2).bind fun sq =>
        (jcAbOC sq.2 labPbScalar ([sp.scalar].flatMap Fp2.toBytes)).bind fun t4 =>
          (jcScVerifyOC (jcClaimed P s hist sp acc dr.1) (slotShape P s).2.2
              ((slotShape P s).1 + (slotShape P s).2.1) sp.rounds t4).bind fun sv =>
            (jcAbOC sv.2 labPbTerm (sp.terms.flatMap Fp2.toBytes)).bind fun t6 =>
              .ret (jcJSlotStepX P k s hist sp acc dr (challengeFp2Of sq.1, sq.2) sv t6)

theorem jcSlotStepOC_run (G : QB L → Dig) (P : BlockParams) (k s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc)
    (t : Tr) : (jcSlotStepOC P k s hist sp acc t).run G = jSlotStep (liftH G) P k s hist sp acc t := by
  rw [jcJSlotStep_eq]
  simp only [jcSlotStepOC, OC.run_bind, jcChVecOC_run, jcAbOC_run, jcSqOC_run, jcScVerifyOC_run, OC.run, jcCt, jcSv,
    Tr.challengeFp2, Tr.absorbU64, Tr.absorbFp2]

/-- One slot's query budget: the draws, four transcript operations, two per sumcheck round. -/
def jcSlotB (P : BlockParams) (s : ℕ) : ℕ := P.draws s + 4 + 2 * ((slotShape P s).1 + (slotShape P s).2.1)

theorem jcSlotStepOC_bounded (P : BlockParams) (k s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc) (t : Tr) :
    (jcSlotStepOC (L := L) P k s hist sp acc t).Bounded (jcSlotB P s) := by
  have hb : (jcSlotStepOC (L := L) P k s hist sp acc t).Bounded (P.draws s + (1 + (1 + (1 +
      (2 * ((slotShape P s).1 + (slotShape P s).2.1) + (1 + 0)))))) :=
    OC.Bounded.bind (jcChVecOC_bounded (L := L) t (P.draws s)) fun dr =>
      OC.Bounded.bind (jcAbOC_bounded (L := L) dr.2 _ _) fun t2 =>
        OC.Bounded.bind (jcSqOC_bounded (L := L) t2) fun sq =>
          OC.Bounded.bind (jcAbOC_bounded (L := L) sq.2 _ _) fun t4 =>
            OC.Bounded.bind (jcScVerifyOC_bounded (L := L) _ _ _ sp.rounds t4) fun sv =>
              OC.Bounded.bind (jcAbOC_bounded (L := L) sv.2 _ _) fun t6 =>
                (trivial : OC.Bounded (OC.ret (jcJSlotStepX P k s hist sp acc dr (challengeFp2Of sq.1, sq.2) sv t6) :
                  OC (QB L) Dig _) 0)
  refine hb.mono ?_
  unfold jcSlotB
  omega

/-- **`argument_with_joint`'s slot loop as an oracle computation.** -/
def jcSlotsLoopOC (P : BlockParams) (k : ℕ) (b g a : Fp2) :
    List SlotRec → ℕ → List SlotProof → Acc → List (Lane × TermClaim) → Tr →
      OC (QB L) Dig (Except String (List SlotRec × Acc × List (Lane × TermClaim) × Tr))
  | recs, _, [], acc, ios, t => .ret (.ok (recs, acc, ios, t))
  | recs, s, sp :: sps, acc, ios, t =>
    (jcSlotStepOC P k s (histOf b g a recs) sp acc t).bind fun x =>
      match x with
      | .error e => .ret (.error e)
      | .ok (r, acc', new, t') => jcSlotsLoopOC P k b g a (recs ++ [r]) (s + 1) sps acc' (ios ++ new) t'

theorem jcSlotsLoopOC_run (G : QB L → Dig) (P : BlockParams) (k : ℕ) (b g a : Fp2) :
    ∀ (recs : List SlotRec) (s : ℕ) (sps : List SlotProof) (acc : Acc) (ios : List (Lane × TermClaim)) (t : Tr),
      (jcSlotsLoopOC P k b g a recs s sps acc ios t).run G = jSlotsLoop (liftH G) P k b g a recs s sps acc ios t
  | recs, s, [], acc, ios, t => rfl
  | recs, s, sp :: sps, acc, ios, t => by
    simp only [jcSlotsLoopOC, jSlotsLoop, OC.run_bind, jcSlotStepOC_run]
    cases jSlotStep (liftH G) P k s (histOf b g a recs) sp acc t with
    | error e => rfl
    | ok x =>
      obtain ⟨r, acc', new, t'⟩ := x
      exact jcSlotsLoopOC_run G P k b g a (recs ++ [r]) (s + 1) sps acc' (ios ++ new) t'

/-- The slot loop's budget: slots `s, s + 1, …, s + n − 1`. -/
def jcSlotsB (P : BlockParams) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | s, n + 1 => jcSlotB P s + jcSlotsB P (s + 1) n

theorem jcSlotsB_mono (P : BlockParams) : ∀ (s n m : ℕ), n ≤ m → jcSlotsB P s n ≤ jcSlotsB P s m
  | _, 0, _, _ => Nat.zero_le _
  | s, n + 1, 0, h => absurd h (by omega)
  | s, n + 1, m + 1, h => by
    simp only [jcSlotsB]
    have := jcSlotsB_mono P (s + 1) n m (by omega)
    omega

theorem jcSlotsLoopOC_bounded (P : BlockParams) (k : ℕ) (b g a : Fp2) :
    ∀ (recs : List SlotRec) (s : ℕ) (sps : List SlotProof) (acc : Acc) (ios : List (Lane × TermClaim)) (t : Tr),
      (jcSlotsLoopOC (L := L) P k b g a recs s sps acc ios t).Bounded (jcSlotsB P s sps.length)
  | recs, s, [], acc, ios, t => trivial
  | recs, s, sp :: sps, acc, ios, t => by
    simp only [jcSlotsLoopOC, List.length_cons, jcSlotsB]
    refine OC.Bounded.bind (jcSlotStepOC_bounded P k s _ sp acc t) fun x => ?_
    cases x with
    | error e => trivial
    | ok x =>
      obtain ⟨r, acc', new, t'⟩ := x
      exact jcSlotsLoopOC_bounded P k b g a (recs ++ [r]) (s + 1) sps acc' (ios ++ new) t'

end OCs

/-! ## 3. The source part -/

section Src

variable {L : ℕ} {SrcC FP : Type}

/-- The source claims of a slot loop's outcome (`finishClaims` then `jSourceClaims`), `d0` on a refusal. -/
def jcSrcOut (J : JParams SrcC FP) (d0 : SrcC × List Fp2 × List Fp2)
    (res : Except String (List SlotRec × Acc × List (Lane × TermClaim) × Tr)) : SrcC × List Fp2 × List Fp2 :=
  match res with
  | .ok (_, acc, _, _) => (jSourceClaims J acc.claims.a (acc.claims.h ++ [J.P.logupSumClaim])).getD d0
  | .error _ => d0

/-- **Block `j`'s source part**: `absorb_source(A)` and `M`, `β`, `γ`, `α`, `absorb_source(H)`, the slot loop,
`jSourceClaims`; a frame with more than `nB j` slots answers `d0` at once. -/
def jcSrcOC (J : ℕ → JParams SrcC FP) (nB : ℕ → ℕ) (d0 : SrcC × List Fp2 × List Fp2) (j : ℕ)
    (fr : Core × Option (List UInt8)) (t0 : Tr) : OC (QB L) Dig (SrcC × List Fp2 × List Fp2) :=
  if fr.1.slots.length ≤ nB j then
    (jcOpsN 7 t0 (jRootOpsA (J j).srcA fr.1)).bind fun t1 =>
      (jcSqOC t1).bind fun b =>
        (jcSqOC b.2).bind fun g =>
          (jcSqOC g.2).bind fun a =>
            (jcOpsN 6 a.2 (jRootOpsH (J j).srcH fr.1)).bind fun tH =>
              (jcSlotsLoopOC (J j).P j (challengeFp2Of b.1) (challengeFp2Of g.1) (challengeFp2Of a.1) [] 0 fr.1.slots
                  {} [] tH).bind fun res =>
                .ret (jcSrcOut (J j) d0 res)
  else .ret d0

/-- **The source part's budget**: `7 + 3 + 6` header operations and the slot loop's budget at `nB j` slots. -/
theorem jcSrcOC_bounded (J : ℕ → JParams SrcC FP) (nB : ℕ → ℕ) (d0 : SrcC × List Fp2 × List Fp2) (j : ℕ)
    (fr : Core × Option (List UInt8)) (t0 : Tr) :
    (jcSrcOC (L := L) J nB d0 j fr t0).Bounded (16 + jcSlotsB (J j).P 0 (nB j)) := by
  by_cases hl : fr.1.slots.length ≤ nB j
  · have hb : (jcSrcOC (L := L) J nB d0 j fr t0).Bounded (7 + (1 + (1 + (1 + (6 + (jcSlotsB (J j).P 0 (nB j)
        + 0)))))) := by
      rw [jcSrcOC, ite_eq_left_of_eq_true _ _ (eq_true hl)]
      exact OC.Bounded.bind (jcOpsN_bounded (L := L) 7 t0 _) fun t1 =>
        OC.Bounded.bind (jcSqOC_bounded (L := L) t1) fun b =>
          OC.Bounded.bind (jcSqOC_bounded (L := L) b.2) fun g =>
            OC.Bounded.bind (jcSqOC_bounded (L := L) g.2) fun a =>
              OC.Bounded.bind (jcOpsN_bounded (L := L) 6 a.2 _) fun tH =>
                OC.Bounded.bind (OC.Bounded.mono (jcSlotsLoopOC_bounded (L := L) (J j).P j (challengeFp2Of b.1)
                    (challengeFp2Of g.1) (challengeFp2Of a.1) [] 0 fr.1.slots {} [] tH)
                    (jcSlotsB_mono (J j).P 0 _ _ hl)) fun res =>
                  (trivial : OC.Bounded (OC.ret (jcSrcOut (J j) d0 res) : OC (QB L) Dig _) 0)
    exact hb.mono (by omega)
  · rw [jcSrcOC, ite_eq_right_of_eq_false _ _ (eq_false hl)]
    trivial

/-- Every slot has at least four operations, so the slots' operations number at least the slots. -/
theorem jcFullOps_length (P : BlockParams) : ∀ (s : ℕ) (sps : List SlotProof), sps.length ≤ (fullOps P s sps).length
  | _, [] => Nat.zero_le _
  | s, sp :: sps => by
    have := jcFullOps_length P (s + 1) sps
    simp only [fullOps, List.length_append, List.length_cons, slotPreOps]
    omega

variable {Bytes InSeg OutSeg Blk WideClaims JointProof : Type}

/-- **THE SOURCE PART MEETS `JcSrcRep`**: with the cap `JcLenRep` (which bounds the slot count), on every accepted
block stage `jcSrcOC` returns the stage's source claims. -/
theorem jcSrcRep (R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (J : ℕ → JParams SrcC FP) (tags : Role → MTag) (cfg : BlockCfg) (first : SrcC → FirstBlock FP) (mS : ℕ → ℕ)
    (nB : ℕ → ℕ) (hnB : JcLenRep R J tags cfg first mS nB) (d0 : SrcC × List Fp2 × List Fp2) :
    JcSrcRep R J tags cfg first (jcSrcOC J nB d0) := by
  intro G s b j hj tr c tr' c' Bk
  -- the cap bounds the slot count
  have hlen := hnB G s b j hj tr c tr' c' Bk
  have hsl : Bk.fr.1.slots.length ≤ nB j := by
    have h1 := jcFullOps_length (J j).P 0 Bk.fr.1.slots
    simp only [jBlkOps, List.length_append] at hlen
    omega
  -- the header and the challenges
  obtain ⟨hH, -⟩ := blockRun_slots (liftH G) J tags cfg first (R G) s b j tr c tr' c' Bk
  have hA : Bk.tA = absorbSource (liftH G) ((R G).absorbStage j tr) labA Bk.fr.1.aRoot (J j).srcA := by
    have h1 : some (absorbSource (liftH G) ((R G).absorbStage j tr) labA Bk.fr.1.aRoot (J j).srcA) = some Bk.tA :=
      Bk.hA
    exact (Option.some.inj h1).symm
  have hbga : jBga (liftH G) (J j) Bk.fr.1 ((R G).absorbStage j tr) = (Bk.ch, Bk.tC) := by
    have hch := Bk.hch
    rw [hA] at hch
    exact congrArg Prod.swap hch
  have hch := jBga_eq (liftH G) (J j) Bk.fr.1 ((R G).absorbStage j tr)
  rw [hbga] at hch
  -- the slot loop
  have hloop : ∃ rs, jSlotsLoop (liftH G) (J j).P j Bk.ch.1 Bk.ch.2.1 Bk.ch.2.2 [] 0 Bk.fr.1.slots {} [] Bk.tH
      = .ok (rs, Bk.acc, Bk.recs, Bk.tS) := by
    have hsl' := Bk.hslots
    simp only [jBlockSteps] at hsl'
    split at hsl'
    · rename_i rs acc ios t' heq
      simp only [Option.some.injEq, Prod.mk.injEq] at hsl'
      obtain ⟨rfl, rfl, rfl⟩ := hsl'
      exact ⟨rs, heq⟩
    · cases hsl'
  obtain ⟨rs, hloop⟩ := hloop
  -- the source claims
  have hsc : jSourceClaims (J j) Bk.acc.claims.a (Bk.acc.claims.h ++ [(J j).P.logupSumClaim]) = some Bk.sc := by
    have h1 := Bk.hsc
    simp only [jBlockSteps] at h1
    exact h1
  -- the computation
  have e1 : (jcOpsN (L := L) 7 ((R G).absorbStage j tr) (jRootOpsA (J j).srcA Bk.fr.1)).run G
      = runOps (liftH G) ((R G).absorbStage j tr) (jRootOpsA (J j).srcA Bk.fr.1) :=
    jcOpsN_run G 7 _ _ (by simp [jRootOpsA, srcOps])
  have hTH : Bk.tH = runOps (liftH G) ((((runOps (liftH G) ((R G).absorbStage j tr)
      (jRootOpsA (J j).srcA Bk.fr.1)).squeeze (liftH G)).2.squeeze (liftH G)).2.squeeze (liftH G)).2
      (jRootOpsH (J j).srcH Bk.fr.1) := by
    rw [hH, jRootOps, runOps_append, runOps_append]
    simp only [runOps]
  have e2 : ∀ t : Tr, (jcOpsN (L := L) 6 t (jRootOpsH (J j).srcH Bk.fr.1)).run G
      = runOps (liftH G) t (jRootOpsH (J j).srcH Bk.fr.1) :=
    fun t => jcOpsN_run G 6 _ _ (by simp [jRootOpsH, srcOps])
  rw [jcSrcOC, ite_eq_left_of_eq_true _ _ (eq_true hsl)]
  simp only [OC.run_bind, e1, jcSqOC_run, e2, jcSlotsLoopOC_run, OC.run]
  rw [← hTH]
  have hb : Bk.ch = (challengeFp2Of ((runOps (liftH G) ((R G).absorbStage j tr)
      (jRootOpsA (J j).srcA Bk.fr.1)).squeeze (liftH G)).1,
      challengeFp2Of (((runOps (liftH G) ((R G).absorbStage j tr)
        (jRootOpsA (J j).srcA Bk.fr.1)).squeeze (liftH G)).2.squeeze (liftH G)).1,
      challengeFp2Of ((((runOps (liftH G) ((R G).absorbStage j tr)
        (jRootOpsA (J j).srcA Bk.fr.1)).squeeze (liftH G)).2.squeeze (liftH G)).2.squeeze (liftH G)).1) := hch
  rw [hb] at hloop
  rw [hloop, jcSrcOut, hsc]
  rfl

/-- **`JcBlkRep` with the source part discharged**: R2a's `jcBlkRep_of` at `srcOC := jcSrcOC J nB d0`; the premises
left are the terminal part's `JcTermRep` (R2c) and the deterministic facts. -/
theorem jcBlkRep_src {Bytes InSeg OutSeg Blk WideClaims JointProof : Type}
    (R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (J : ℕ → JParams SrcC FP) (tags : Role → MTag) (cfg : BlockCfg) (first : SrcC → FirstBlock FP)
    (mtag : ℕ → MTag) (mS : ℕ → ℕ) (hPm : ∀ k, (J k).P.maskVerify = maskField (mtag k) (mS k))
    (bdig0 : ℕ → Dig) (hRs : ∀ G, (R G).absorbStage = jStageAbsC (liftH G) bdig0)
    (hd : ∀ (G : QB L → Dig) (s : List Bytes) (b : Dig) (j : ℕ) (tr : Tr) (c : Census) (tr' : Tr) (c' : Census)
      (Bk : BlockRun (R G) (jBlockSteps (liftH G) J) (jBlockTower (liftH G) tags cfg first) s b j tr c tr' c'),
      ∀ i, i < Bk.fr.1.slots.length → 1 ≤ (slotShape (J j).P i).2.2)
    (nB : ℕ → ℕ) (hnB : JcLenRep R J tags cfg first mS nB) (d0 : SrcC × List Fp2 × List Fp2)
    (termOC : ℕ → Core × Option (List UInt8) → SrcC × List Fp2 × List Fp2 → Tr → OC (QB L) Dig Tr)
    (hterm : JcTermRep R J tags cfg first termOC) :
    JcBlkRep R J tags cfg first mS bdig0 (jcBlkOC J mS bdig0 nB (jcSrcOC J nB d0) termOC) :=
  jcBlkRep_of R J tags cfg first mtag mS hPm bdig0 hRs hd nB hnB (jcSrcOC J nB d0)
    (jcSrcRep R J tags cfg first mS nB hnB d0) termOC hterm

end Src

/-! ## 4. Non-vacuity -/

section NonVac

/-- The fixture's source part (`L = 256`): J's fixture block parameters, cap `0`, default `((), [], [])`. -/
def ncSrcOC (fr : Core × Option (List UInt8)) (t : Tr) : OC (QB 256) Dig (Unit × List Fp2 × List Fp2) :=
  jcSrcOC (fun _ => ncJP) (fun _ => 0) ((), [], []) 0 fr t

theorem ncSrcOC_bounded (fr : Core × Option (List UInt8)) (t : Tr) :
    (ncSrcOC fr t).Bounded (16 + jcSlotsB ncJP.P 0 0) :=
  jcSrcOC_bounded (L := 256) (fun _ => ncJP) (fun _ => 0) ((), [], []) 0 fr t

/-- **Failure fixture**: on the empty-slot core the source part is NOT bounded by `0` (the first `absorb_source(A)`
absorb, of the 32-byte root, is asked). -/
theorem ncSrcOC_not_bounded0 (t : Tr) : ¬ (ncSrcOC (ncCore, none) t).Bounded 0 := by
  have h : (absorbMsg t.state labA zeroDig.toList).length ≤ 256 := by
    simp only [absorbMsg, List.length_append, le64_length, List.Vector.toList_length]
    simp [labA]
  simp [ncSrcOC, jcSrcOC, ncCore, jcOpsN, jRootOpsA, srcOps, jOpsOC, h, OC.bind, OC.Bounded]

/-- **Over the cap** (one slot, cap `0`) the source part answers the default with no query. -/
theorem ncSrcOC_capped (sp : SlotProof) (t : Tr) (G : QB 256 → Dig) :
    (ncSrcOC ({ ncCore with slots := [sp] }, none) t).run G = ((), [], [])
      ∧ (ncSrcOC ({ ncCore with slots := [sp] }, none) t).Bounded 0 := by
  simp [ncSrcOC, jcSrcOC, OC.run, OC.Bounded]

/-- The component's non-vacuity (gate convention): the fixture's source part is bounded by `16 + jcSlotsB ncJP.P 0 0`
(that is `16`: cap `0`, no slot budget), not bounded by `0` on the empty-slot core, and answers the default over the
cap. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Tr × SlotProof
  premises _ := True
  honestAccepts x := (ncSrcOC (ncCore, none) x.1).Bounded (16 + jcSlotsB ncJP.P 0 0)
    ∧ ¬ (ncSrcOC (ncCore, none) x.1).Bounded 0
    ∧ (∀ G : QB 256 → Dig, (ncSrcOC ({ ncCore with slots := [x.2] }, none) x.1).run G = ((), [], []))

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(⟨zeroDig, 0, none⟩, ⟨Fp2.zero, [], []⟩), trivial, ncSrcOC_bounded _ _, ncSrcOC_not_bounded0 _,
    fun G => (ncSrcOC_capped _ _ G).1⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.SrcRep
