/-
The shared query-log model of the honest prover, part 39: J's run verifier `ZK60.J.accept` by queries, generic over
the verifier's signature.

* **`StepsOC`**: one oracle computation per step of `accept` that hashes (the position tag, the three decoders, the
  root bind, the stage absorb, the block's absorbs, draws, slot loop and mask check, the two stages, the two towers);
  **`RunsAt`**: each one's run at an oracle is the step itself, on every input;
* `ofoldM` (`List.foldlM` in `Option` by queries), **`blockStepOC`** (`blockStep`), **`accTailOC`** (OUT-C and the joint
  tower), **`acceptOC`** (`accept`); every pure step is the step's own value;
* **`acceptOC_run`**: `(acceptOC (pureR R) (pureB B) X …).run G = accept E R B St BT JT l segs` when the components
  run as the steps; the verifier by queries reads only the non-hashing steps `PureR`/`PureB` as values, so it is
  defined without the oracle.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at a concrete signature, an entry whose rulings are not built is refused
by `acceptOC` before any query (the failure control), and its run is `accept`'s refusal.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.JRunAccept
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLBase

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JPrivacy.QLVAcc

open ZK60 ZK60.J ZK60.B6b
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (obind obind_run obind_bounded AllRet allRet_ret allRet_bind
  bounded_bind_dep ret_bounded)

/-! ## 1. The hashing steps by queries -/

/-- The steps of `accept` that hash, as oracle computations over queries `I` and answers `O`. -/
structure StepsOC (S : Sig) (I O : Type) where
  pos : S.TS → OC I O S.Dig
  decodeIn : S.Bytes → S.Dig → S.Dig → OC I O (Option (S.InSeg × S.Dig × S.Dig))
  bindRoot : S.Dig → S.Dig → S.TS → OC I O S.TS
  decodeFrame : ℕ → S.Bytes → S.Dig → S.Dig → OC I O (Option (S.Frame × S.Dig))
  absorbStage : ℕ → S.TS → OC I O S.TS
  decodeOut : S.Bytes → S.Dig → S.Dig → OC I O (Option (S.OutSeg × S.JointProof × S.Dig))
  absorbA : ℕ → S.Frame → S.TS → OC I O (Option S.TS)
  absorbM : S.Frame → S.TS → OC I O S.TS
  challenges : S.TS → OC I O (S.TS × S.Chal)
  absorbH : ℕ → S.Frame → S.TS → OC I O (Option S.TS)
  slots : ℕ → S.Blk → S.Frame → S.Chal → S.TS → OC I O (Option (S.TS × List (Lane × TermClaim) × S.Acc))
  maskVerify : ℕ → S.Frame → S.Acc → S.TS → OC I O (Option S.TS)
  tower : S.Dig → S.Dig → S.SrcClaims → S.TowerProof → S.TS → OC I O (Option S.TS)
  inC : S.InSeg → S.TS → OC I O (Option (S.TS × List (Lane × TermClaim) × List S.SeqClaim × Option S.Dig))
  outC : S.OutSeg → S.TS → OC I O (Option (S.TS × List (Lane × TermClaim) × List S.SeqClaim))
  joint : S.Dig → S.WideClaims → S.JointProof → S.TS → OC I O (Option S.TS)

variable {S : Sig} {I O : Type}

/-- **The components run as the steps** at the oracle `G`, on every input. -/
structure RunsAt (G : I → O) (R : RunSteps S) (B : BlockSteps S) (St : StageSteps S)
    (BT : BlockTowerIface S.TS S.CS S.Dig S.SrcClaims S.TowerProof)
    (JT : TowerIface S.TS S.CS S.Dig S.WideClaims S.JointProof) (X : StepsOC S I O) : Prop where
  pos : ∀ t, (X.pos t).run G = R.pos t
  decodeIn : ∀ b d s, (X.decodeIn b d s).run G = R.decodeIn b d s
  bindRoot : ∀ b r t, (X.bindRoot b r t).run G = R.bindRoot b r t
  decodeFrame : ∀ k b d s, (X.decodeFrame k b d s).run G = R.decodeFrame k b d s
  absorbStage : ∀ k t, (X.absorbStage k t).run G = R.absorbStage k t
  decodeOut : ∀ b d s, (X.decodeOut b d s).run G = R.decodeOut b d s
  absorbA : ∀ k fr t, (X.absorbA k fr t).run G = B.absorbA k fr t
  absorbM : ∀ fr t, (X.absorbM fr t).run G = B.absorbM fr t
  challenges : ∀ t, (X.challenges t).run G = B.challenges t
  absorbH : ∀ k fr t, (X.absorbH k fr t).run G = B.absorbH k fr t
  slots : ∀ k blk fr ch t, (X.slots k blk fr ch t).run G = B.slots k blk fr ch t
  maskVerify : ∀ k fr acc t, (X.maskVerify k fr acc t).run G = B.maskVerify k fr acc t
  tower : ∀ a h sc pf t, (X.tower a h sc pf t).run G = towerVerify BT a h sc pf t
  inC : ∀ s t, (X.inC s t).run G = St.inC s t
  outC : ∀ s t, (X.outC s t).run G = St.outC s t
  joint : ∀ root wc pf t, (X.joint root wc pf t).run G = jointVerify JT root wc pf t

/-! ## 2. The verifier by queries -/

/-- The steps of `RunSteps` that do not hash (read by the verifier by queries as values). -/
structure PureR (S : Sig) where
  state : S.TS → S.Dig
  load : ℕ → Option S.Blk
  passed : ℕ → Bool
  stageOk : ℕ → S.Blk → Bool
  boundary0 : Bool
  boundaryL : Bool
  towerOk : Bool
  wireOk : Bool
  keyed : S.TS → Bool
  layoutOk : ℕ → Bool
  evalClaims : Census → Option S.WideClaims

/-- The steps of `BlockSteps` that do not hash. -/
structure PureB (S : Sig) where
  revision2 : ℕ → Bool
  pre : ℕ → S.Blk → S.Frame → Bool
  aRoot : S.Frame → S.Dig
  hRoot : S.Frame → S.Dig
  finishClaims : ℕ → S.Acc → List S.SeqClaim × List S.SeqClaim × List S.SeqClaim × List S.SeqClaim
  towerDecode : ℕ → S.Frame → Option S.TowerProof
  sourceClaims : ℕ → List S.SeqClaim → List S.SeqClaim → Option S.SrcClaims

/-- The non-hashing part of `RunSteps`. -/
def pureR (R : RunSteps S) : PureR S :=
  ⟨R.state, R.load, R.passed, R.stageOk, R.boundary0, R.boundaryL, R.towerOk, R.wireOk, R.keyed, R.layoutOk,
    R.evalClaims⟩

/-- The non-hashing part of `BlockSteps`. -/
def pureB (B : BlockSteps S) : PureB S :=
  ⟨B.revision2, B.pre, B.aRoot, B.hRoot, B.finishClaims, B.towerDecode, B.sourceClaims⟩


/-- `List.foldlM` in `Option` by oracle computations: stops at the first `none`. -/
def ofoldM {α β : Type} (f : β → α → OC I O (Option β)) : β → List α → OC I O (Option β)
  | b, [] => .ret (some b)
  | b, a :: l => obind (f b a) fun b' => ofoldM f b' l

theorem ofoldM_run {α β : Type} (G : I → O) (f : β → α → OC I O (Option β)) : ∀ (b : β) (l : List α),
    (ofoldM f b l).run G = l.foldlM (m := Option) (fun b a => (f b a).run G) b
  | b, [] => rfl
  | b, a :: l => by
    rw [ofoldM, obind_run, List.foldlM_cons]
    simp only [ofoldM_run G f _ l]
    rfl

section Defs

variable (R : PureR S) (B : PureB S) (X : StepsOC S I O)

/-- **`blockStep` by queries.** -/
def blockStepOC (segs : List S.Bytes) (binding : S.Dig) (st : S.TS × Census) (k : ℕ) :
    OC I O (Option (S.TS × Census)) :=
  match st with
  | (tr, c) =>
  obind (.ret (R.load k)) fun blk =>
  obind (.ret (if (!R.passed k) = true then guard (R.stageOk k blk = true) else some ())) fun _ =>
  obind (.ret (guard (R.layoutOk k = true))) fun _ =>
  obind (.ret segs[k + 1]?) fun raw =>
  (X.pos tr).bind fun p =>
  obind (X.decodeFrame k raw binding p) fun x => match x with
  | (fr, fin) =>
  (X.absorbStage k tr).bind fun tr =>
  obind (.ret (guard (B.revision2 k = true))) fun _ =>
  obind (.ret (guard (B.pre k blk fr = true))) fun _ =>
  obind (X.absorbA k fr tr) fun tr =>
  (X.absorbM fr tr).bind fun tr =>
  (X.challenges tr).bind fun y => match y with
  | (tr, ch) =>
  obind (X.absorbH k fr tr) fun tr =>
  obind (X.slots k blk fr ch tr) fun z => match z with
  | (tr, recs, acc) =>
  obind (.ret (pushAll c (.block k) recs)) fun c =>
  obind (X.maskVerify k fr acc tr) fun tr =>
  match B.finishClaims k acc with
  | (ac, hc, ic, oc) =>
  obind (.ret (B.towerDecode k fr)) fun proof =>
  obind (.ret (B.sourceClaims k ac hc)) fun sc =>
  obind (X.tower (B.aRoot fr) (B.hRoot fr) sc proof tr) fun tr =>
  obind (.ret (guard ((ic.isEmpty && oc.isEmpty) = true))) fun _ =>
  (X.pos tr).bind fun p =>
  obind (.ret (guard (p = fin))) fun _ =>
  .ret (some (tr, c))

/-- **OUT-C and the joint tower by queries** (`accept` after the block loop). -/
def accTailOC (segs : List S.Bytes) (binding root : S.Dig) (tr : S.TS) (c : Census) : OC I O (Option Unit) :=
  obind (.ret (guard (R.towerOk = true))) fun _ =>
  obind (.ret (guard (R.wireOk = true))) fun _ =>
  obind (.ret segs[outIndex]?) fun rawO =>
  (X.pos tr).bind fun p =>
  obind (X.decodeOut rawO binding p) fun x => match x with
  | (outSeg, proof, endO) =>
  obind (.ret (guard (R.boundaryL = true))) fun _ =>
  obind (X.outC outSeg tr) fun y => match y with
  | (tr, recs, ic) =>
  obind (.ret (pushAll c .outC recs)) fun c =>
  obind (.ret (guard (ic.isEmpty = true))) fun _ =>
  obind (.ret (censusFinish c)) fun c =>
  obind (.ret (R.evalClaims c)) fun wc =>
  obind (X.joint root wc proof tr) fun tr =>
  (X.pos tr).bind fun p =>
  .ret (guard (p = endO))

/-- **`accept` after the entry by queries**: IN-C, the block loop, the tail. -/
def accRunOC (segs : List S.Bytes) (tr : S.TS) (raw0 : S.Bytes) : OC I O (Option Unit) :=
  (X.pos tr).bind fun p =>
  obind (X.decodeIn raw0 (R.state tr) p) fun x => match x with
  | (inSeg, root, end0) =>
  obind (.ret (guard (R.towerOk = true))) fun _ =>
  obind (.ret (guard (R.keyed tr = true))) fun _ =>
  (X.bindRoot (R.state tr) root tr).bind fun tr' =>
  obind (X.inC inSeg tr') fun y => match y with
  | (tr', recs, pending, bRoot) =>
  obind (.ret (pushAll [] .inC recs)) fun c =>
  obind (.ret (guard ((pending.isEmpty && bRoot.isNone) = true))) fun _ =>
  (X.pos tr').bind fun p =>
  obind (.ret (guard (p = end0))) fun _ =>
  obind (ofoldM (blockStepOC R B X segs (R.state tr)) (tr', c) (List.range blocks)) fun z => match z with
  | (tr', c) => accTailOC R X segs (R.state tr) root tr' c

/-- The entry's checks (pure): the transcript and the IN-C segment's bytes. -/
def entryChecks (E : Entry S) (l : ℕ) (segs : List S.Bytes) : Option (S.TS × S.Bytes) := do
  guard (E.rulingsBuilt = true)
  guard (E.tierOk = true)
  guard (E.minBits ≤ E.floorBits)
  guard (E.blockCount = l ∧ segs.length = l + 2)
  guard (E.fitsNtt = true)
  guard (E.tablesOk = true)
  if (!E.legacyStack) = true then
    for k in List.range l do
      let blk ← R.load k
      guard (R.stageOk k blk = true)
  let tr ← E.transcript
  guard (E.isJoint = true)
  guard (segs.length = segments ∧ l = blocks)
  guard (R.boundary0 = true)
  let raw0 ← segs[0]?
  pure (tr, raw0)

/-- **J's run verifier by queries.** -/
def acceptOC (E : Entry S) (l : ℕ) (segs : List S.Bytes) : OC I O (Option Unit) :=
  match entryChecks R E l segs with
  | none => .ret none
  | some (tr, raw0) => accRunOC R B X segs tr raw0

end Defs

/-! ## 3. The run -/

section Run

variable (R : RunSteps S) (B : BlockSteps S) (St : StageSteps S)
  (BT : BlockTowerIface S.TS S.CS S.Dig S.SrcClaims S.TowerProof)
  (JT : TowerIface S.TS S.CS S.Dig S.WideClaims S.JointProof)

/-- `accept` after the entry (pure; the same steps as `accept`). -/
def accRunP (segs : List S.Bytes) (tr : S.TS) (raw0 : S.Bytes) : Option Unit := do
  let binding := R.state tr
  let (inSeg, root, end0) ← R.decodeIn raw0 binding (R.pos tr)
  guard (R.towerOk = true)
  guard (R.keyed tr = true)
  let tr := R.bindRoot binding root tr
  let (tr, recs, pending, bRoot) ← St.inC inSeg tr
  let c ← pushAll [] .inC recs
  guard ((pending.isEmpty && bRoot.isNone) = true)
  guard (R.pos tr = end0)
  let (tr, c) ← (List.range blocks).foldlM (blockStep R B BT segs binding) (tr, c)
  guard (R.towerOk = true)
  guard (R.wireOk = true)
  let rawO ← segs[outIndex]?
  let (outSeg, proof, endO) ← R.decodeOut rawO binding (R.pos tr)
  guard (R.boundaryL = true)
  let (tr, recs, ic) ← St.outC outSeg tr
  let c ← pushAll c .outC recs
  guard (ic.isEmpty = true)
  let c ← censusFinish c
  let wc ← R.evalClaims c
  let tr ← jointVerify JT root wc proof tr
  guard (R.pos tr = endO)

/-- **`accept` is the entry's checks, then `accRunP`.** -/
theorem accept_eq (E : Entry S) (l : ℕ) (segs : List S.Bytes) :
    accept E R B St BT JT l segs = entryChecks (pureR R) E l segs >>= fun p => accRunP R B St BT JT segs p.1 p.2 := by
  unfold accept entryChecks pureR
  cases E.legacyStack <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind] <;> rfl

variable {R B St BT JT}
variable (X : StepsOC S I O) (G : I → O)

theorem blockStepOC_run (hX : RunsAt G R B St BT JT X) (segs : List S.Bytes) (binding : S.Dig)
    (st : S.TS × Census) (k : ℕ) :
    (blockStepOC (pureR R) (pureB B) X segs binding st k).run G = blockStep R B BT segs binding st k := by
  obtain ⟨tr, c⟩ := st
  unfold blockStepOC blockStep pureR pureB
  simp only [obind_run, OC.run_bind, OC.run, hX.pos, hX.decodeFrame, hX.absorbStage, hX.absorbA, hX.absorbM,
    hX.challenges, hX.absorbH, hX.slots, hX.maskVerify, hX.tower]
  cases R.passed k <;> rfl

theorem accRunOC_run (hX : RunsAt G R B St BT JT X) (segs : List S.Bytes) (tr : S.TS) (raw0 : S.Bytes) :
    (accRunOC (pureR R) (pureB B) X segs tr raw0).run G = accRunP R B St BT JT segs tr raw0 := by
  unfold accRunOC accTailOC accRunP
  simp only [obind_run, OC.run_bind, OC.run, hX.pos, hX.decodeIn, hX.bindRoot, hX.inC, ofoldM_run,
    blockStepOC_run X G hX, hX.decodeOut, hX.outC, hX.joint]
  rfl

/-- **J's run verifier by queries runs as `accept`.** -/
theorem acceptOC_run (hX : RunsAt G R B St BT JT X) (E : Entry S) (l : ℕ) (segs : List S.Bytes) :
    (acceptOC (pureR R) (pureB B) X E l segs).run G = accept E R B St BT JT l segs := by
  rw [accept_eq, acceptOC]
  cases entryChecks (pureR R) E l segs with
  | none => rfl
  | some p => exact accRunOC_run X G hX segs p.1 p.2

end Run

/-! ## 4. The budget -/

section Budget

/-- A pure step costs its continuation (which may use the step's value). -/
theorem oret_bounded {α β : Type} (x : Option α) (k : α → OC I O (Option β)) (n : ℕ)
    (hk : ∀ y, x = some y → (k y).Bounded n) : (obind (.ret x) k).Bounded n := by
  rcases x with _ | y
  · trivial
  · exact hk y rfl

/-- **A dependent `obind` budget**: the continuation need only be bounded on the values the first part can return. -/
theorem oBindDep_bounded {α β : Type} {Q : α → Prop} {A : OC I O (Option α)} {k : α → OC I O (Option β)} {a b : ℕ}
    (hA : A.Bounded a) (hP : AllRet (fun o => ∀ v, o = some v → Q v) A) (hk : ∀ v, Q v → (k v).Bounded b) :
    (obind A k).Bounded (a + b) := by
  unfold obind
  refine bounded_bind_dep hA hP fun o ho => ?_
  rcases o with _ | v
  · trivial
  · exact hk v (ho v rfl)

/-- Summed budget of `ofoldM`: element `a` costs `bf a` from every state. -/
theorem ofoldM_bounded_sum {α β : Type} (f : β → α → OC I O (Option β)) (bf : α → ℕ)
    (hf : ∀ b a, (f b a).Bounded (bf a)) : ∀ (b : β) (l : List α), (ofoldM f b l).Bounded (l.map bf).sum
  | b, [] => trivial
  | b, a :: l => by
    rw [ofoldM]
    refine OC.Bounded.mono (obind_bounded (hf b a) fun b' => ofoldM_bounded_sum f bf hf b' l) ?_
    simp only [List.map_cons, List.sum_cons]
    omega

/-- The components' budgets: per block `k` for the block steps; the shape facts they rest on (`PIn`, `POut` of the
decoded stage segments, `PF k` of a decoded block frame). -/
structure Costs (S : Sig) where
  pos : ℕ
  decIn : ℕ
  bindRoot : ℕ
  inC : ℕ
  frame : ℕ → ℕ
  stage : ℕ → ℕ
  absA : ℕ → ℕ
  absM : ℕ → ℕ
  chal : ℕ → ℕ
  absH : ℕ → ℕ
  slots : ℕ → ℕ
  mask : ℕ → ℕ
  tower : ℕ → ℕ
  decOut : ℕ
  outC : ℕ
  joint : ℕ
  PIn : S.InSeg → Prop
  POut : S.OutSeg → Prop
  PF : ℕ → S.Frame → Prop

/-- **The components keep their budgets** (`slots` at a decoded frame's shape, the stages at their decoded segments'
shapes, the block tower at the source claims `sourceClaims` returns, the joint tower at the wide claims of a finished
census). -/
structure BoundedBy (R : PureR S) (B : PureB S) (X : StepsOC S I O) (cs : Costs S) : Prop where
  pos : ∀ t, (X.pos t).Bounded cs.pos
  decodeIn : ∀ b d s, (X.decodeIn b d s).Bounded cs.decIn
  decodeInP : ∀ b d s, AllRet (fun o => ∀ v, o = some v → cs.PIn v.1) (X.decodeIn b d s)
  bindRoot : ∀ b r t, (X.bindRoot b r t).Bounded cs.bindRoot
  inC : ∀ s t, cs.PIn s → (X.inC s t).Bounded cs.inC
  decodeFrame : ∀ k b d s, (X.decodeFrame k b d s).Bounded (cs.frame k)
  decodeFrameP : ∀ k b d s, AllRet (fun o => ∀ v, o = some v → cs.PF k v.1) (X.decodeFrame k b d s)
  absorbStage : ∀ k t, (X.absorbStage k t).Bounded (cs.stage k)
  absorbA : ∀ k fr t, (X.absorbA k fr t).Bounded (cs.absA k)
  absorbM : ∀ k fr t, (X.absorbM fr t).Bounded (cs.absM k)
  challenges : ∀ k t, (X.challenges t).Bounded (cs.chal k)
  absorbH : ∀ k fr t, (X.absorbH k fr t).Bounded (cs.absH k)
  slots : ∀ k blk fr ch t, cs.PF k fr → (X.slots k blk fr ch t).Bounded (cs.slots k)
  maskVerify : ∀ k fr acc t, (X.maskVerify k fr acc t).Bounded (cs.mask k)
  tower : ∀ k ac hc sc, B.sourceClaims k ac hc = some sc → ∀ a h pf t, (X.tower a h sc pf t).Bounded (cs.tower k)
  decodeOut : ∀ b d s, (X.decodeOut b d s).Bounded cs.decOut
  decodeOutP : ∀ b d s, AllRet (fun o => ∀ v, o = some v → cs.POut v.1) (X.decodeOut b d s)
  outC : ∀ s t, cs.POut s → (X.outC s t).Bounded cs.outC
  joint : ∀ c c' wc, censusFinish c = some c' → R.evalClaims c' = some wc → ∀ root pf t,
    (X.joint root wc pf t).Bounded cs.joint

/-- One block step's budget. -/
def blockB (cs : Costs S) (k : ℕ) : ℕ :=
  cs.pos + (cs.frame k + (cs.stage k + (cs.absA k + (cs.absM k + (cs.chal k + (cs.absH k + (cs.slots k +
    (cs.mask k + (cs.tower k + (cs.pos + 0))))))))))

/-- The tail's budget (OUT-C and the joint tower). -/
def accTailB (cs : Costs S) : ℕ := cs.pos + (cs.decOut + (cs.outC + (cs.joint + (cs.pos + 0))))

/-- **The run verifier's budget.** -/
def acceptB (cs : Costs S) : ℕ :=
  cs.pos + (cs.decIn + (cs.bindRoot + (cs.inC + (cs.pos + (((List.range blocks).map (blockB cs)).sum +
    accTailB cs)))))

variable {R : PureR S} {B : PureB S} {X : StepsOC S I O} {cs : Costs S}

theorem blockStepOC_bounded (hb : BoundedBy R B X cs) (segs : List S.Bytes) (binding : S.Dig)
    (st : S.TS × Census) (k : ℕ) : (blockStepOC R B X segs binding st k).Bounded (blockB cs k) := by
  obtain ⟨tr, c⟩ := st
  unfold blockStepOC blockB
  refine oret_bounded _ _ _ fun blk _ => oret_bounded _ _ _ fun _ _ => oret_bounded _ _ _ fun _ _ =>
    oret_bounded _ _ _ fun raw _ => ?_
  refine OC.Bounded.bind (hb.pos tr) fun p => ?_
  refine oBindDep_bounded (hb.decodeFrame k raw binding p) (hb.decodeFrameP k raw binding p) fun x hx => ?_
  obtain ⟨fr, fin⟩ := x
  refine OC.Bounded.bind (hb.absorbStage k tr) fun tr => ?_
  refine oret_bounded _ _ _ fun _ _ => oret_bounded _ _ _ fun _ _ => ?_
  refine obind_bounded (hb.absorbA k fr tr) fun tr => ?_
  refine OC.Bounded.bind (hb.absorbM k fr tr) fun tr => ?_
  refine OC.Bounded.bind (hb.challenges k tr) fun y => ?_
  obtain ⟨tr, ch⟩ := y
  refine obind_bounded (hb.absorbH k fr tr) fun tr => ?_
  refine obind_bounded (hb.slots k blk fr ch tr hx) fun z => ?_
  obtain ⟨tr, recs, acc⟩ := z
  refine oret_bounded _ _ _ fun c _ => ?_
  refine obind_bounded (hb.maskVerify k fr acc tr) fun tr => ?_
  obtain ⟨ac, hc, ic, oc⟩ := B.finishClaims k acc
  refine oret_bounded _ _ _ fun proof _ => oret_bounded _ _ _ fun sc hsc => ?_
  refine obind_bounded (hb.tower k ac hc sc hsc _ _ proof tr) fun tr => ?_
  refine oret_bounded _ _ _ fun _ _ => ?_
  refine OC.Bounded.bind (hb.pos tr) fun p => ?_
  exact oret_bounded _ _ _ fun _ _ => ret_bounded (I := I) (O := O) _ 0

theorem accTailOC_bounded (hb : BoundedBy R B X cs) (segs : List S.Bytes) (binding root : S.Dig) (tr : S.TS)
    (c : Census) : (accTailOC R X segs binding root tr c).Bounded (accTailB cs) := by
  unfold accTailOC accTailB
  refine oret_bounded _ _ _ fun _ _ => oret_bounded _ _ _ fun _ _ => oret_bounded _ _ _ fun rawO _ => ?_
  refine OC.Bounded.bind (hb.pos tr) fun p => ?_
  refine oBindDep_bounded (hb.decodeOut rawO binding p) (hb.decodeOutP rawO binding p) fun x hx => ?_
  obtain ⟨outSeg, proof, endO⟩ := x
  refine oret_bounded _ _ _ fun _ _ => ?_
  refine obind_bounded (hb.outC outSeg tr hx) fun y => ?_
  obtain ⟨tr, recs, ic⟩ := y
  refine oret_bounded _ _ _ fun c1 _ => oret_bounded _ _ _ fun _ _ => oret_bounded _ _ _ fun c2 hc2 =>
    oret_bounded _ _ _ fun wc hwc => ?_
  refine obind_bounded (hb.joint c1 c2 wc hc2 hwc root proof tr) fun tr => ?_
  exact OC.Bounded.bind (hb.pos tr) fun p => ret_bounded (I := I) (O := O) _ 0

theorem accRunOC_bounded (hb : BoundedBy R B X cs) (segs : List S.Bytes) (tr : S.TS) (raw0 : S.Bytes) :
    (accRunOC R B X segs tr raw0).Bounded (acceptB cs) := by
  unfold accRunOC acceptB
  refine OC.Bounded.bind (hb.pos tr) fun p => ?_
  refine oBindDep_bounded (hb.decodeIn raw0 (R.state tr) p) (hb.decodeInP raw0 (R.state tr) p) fun x hx => ?_
  obtain ⟨inSeg, root, end0⟩ := x
  refine oret_bounded _ _ _ fun _ _ => oret_bounded _ _ _ fun _ _ => ?_
  refine OC.Bounded.bind (hb.bindRoot _ _ _) fun tr' => ?_
  refine obind_bounded (hb.inC inSeg tr' hx) fun y => ?_
  obtain ⟨tr', recs, pending, bRoot⟩ := y
  refine oret_bounded _ _ _ fun c _ => oret_bounded _ _ _ fun _ _ => ?_
  refine OC.Bounded.bind (hb.pos tr') fun p => ?_
  refine oret_bounded _ _ _ fun _ _ => ?_
  refine obind_bounded (ofoldM_bounded_sum _ (blockB cs) (blockStepOC_bounded hb segs (R.state tr)) _ _) fun z => ?_
  obtain ⟨tr', c⟩ := z
  exact accTailOC_bounded hb segs (R.state tr) root tr' c

/-- **J's run verifier by queries asks at most `acceptB cs` queries.** -/
theorem acceptOC_bounded (hb : BoundedBy R B X cs) (E : Entry S) (l : ℕ) (segs : List S.Bytes) :
    (acceptOC R B X E l segs).Bounded (acceptB cs) := by
  unfold acceptOC
  cases entryChecks R E l segs with
  | none => trivial
  | some p => exact accRunOC_bounded hb segs p.1 p.2

end Budget

/-! ## 5. Non-vacuity -/

section NonVac

/-- A concrete signature (every type `Unit`). -/
def uSig : Sig := ⟨Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit⟩

/-- An entry whose rulings are not built. -/
def ncEntry : Entry uSig := ⟨false, true, 97, 97, blocks, true, true, true, some (), true⟩

/-- **Failure control.** `acceptOC` refuses an entry whose rulings are not built, with no query, and so does
`accept`. -/
theorem ncAccept_refuses (R : PureR uSig) (B : PureB uSig) (X : StepsOC uSig Unit Unit) (l : ℕ)
    (segs : List uSig.Bytes) : acceptOC R B X ncEntry l segs = .ret none := rfl

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Entry uSig
  premises e := e = ncEntry
  honestAccepts e := e.rulingsBuilt = false ∧
    (∀ (R : PureR uSig) (B : PureB uSig) (X : StepsOC uSig Unit Unit) l segs,
      acceptOC R B X e l segs = .ret none ∧ (acceptOC R B X e l segs).Bounded 0) ∧
    ∀ (R : RunSteps uSig) (B : BlockSteps uSig) (St : StageSteps uSig)
      (BT : BlockTowerIface uSig.TS uSig.CS uSig.Dig uSig.SrcClaims uSig.TowerProof)
      (JT : TowerIface uSig.TS uSig.CS uSig.Dig uSig.WideClaims uSig.JointProof) l segs,
      accept e R B St BT JT l segs = none

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨ncEntry, rfl, rfl, fun R B X l segs => ⟨ncAccept_refuses R B X l segs, by rw [ncAccept_refuses R B X l segs]; trivial⟩,
    fun _ _ _ _ _ _ _ => rfl⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.QLVAcc
