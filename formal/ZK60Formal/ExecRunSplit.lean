/-
D63 step L9 (the executable verifier), the [A26] split evaluation carried from the block verifier
(`ExecBlockVerifySplitTop.lean`) to a whole classifier run. The Rust verifier evaluates each public table of a slot
through the split form (`hashline/src/private_block/argument.rs`, `run_slot`, on by default); the run-level model
(`ProtocolClassify.lean`, `StageVerifyExec.lean`, `RunBlkU1Spec.lean`) calls the full form. Here:
* the block profile: `d12aBlockProfSplit`, the twin of `d12aBlockProf` whose core calls `blockVerifySplit` (the one
  changed line); `d12aBlockProfSplit_eq` (every field but the core is the original's), `d12aBlockProfSplit_mapError`,
  `d12aBlockProfSplit_ok_iff` (the cores agree once the refusal text is forgotten);
* the stage parts: `StageFS.stageSlotsSplit` (`stageSlots` over `slotsLoopSplit`), `IncV.slotsSplit` and
  `IncV.verifySplit` (stage IN-C over `stSlotsLoopSplit`), `OutcV.verifySplit` (stage OUT-C over `stageSlotsSplit`),
  `incStageVSplit`, `outcStageVSplit`, `classifyRunVSplit` (the run's parts built from them), each with a `_mapError`
  and an `_ok_iff` theorem;
* the run: `SegAgree` (two segment parts agree once the refusal text is forgotten), its congruences through `segStep`,
  `runSegs`, `inSeg`, `blockSeg`, `outSeg`, `RunV.parts` and `classifyVerifyE`; the installed profile's twin run
  verifier `shdU1_runVSplit` (built like `shdU1_runV` from `shdP_incV`, `shdU1_blockProfSplit` and `shdU1_outcV`), and
  **`shdU1_runVSplit_ok_iff`**: the twin run verifier accepts exactly when `shdU1_runV` does, for every argument, with
  no hypothesis.
Every statement is "after `mapError (fun _ => ())`" or an acceptance equivalence: the split form may refuse with
another message.
-/
import ZK60Formal.ExecBlockVerifySplitTop
import ZK60Formal.RunBlkU1Spec
import ZK60Formal.RunShieldU1OpenShell

set_option autoImplicit false

/-! ## The block profile, the split evaluation -/

namespace ZK60.ProtocolClassify

open ZK60 ZK60.Exec ZK60.TokenRun
open ZK60.Exec.Block (posTag blockVerify blockVerifySplit blockVerifySplit_mapError BlockParams ok_iff_of_mapError_unit)

/-- **The D12a block profile, the split evaluation**: `d12aBlockProf` with the core through `blockVerifySplit`. -/
def d12aBlockProfSplit {St : Type} (Pk : ℕ → BlockParams) (sgeom : St → ℕ → ZK60.Exec.Block.SegGeom)
    (check : St → ℕ → Except String Unit) (paths : St → ZK60.Exec.Block.Segment → Except String Unit)
    (digest : St → ℕ → Dig) (bRows bLogN : ℕ → ℕ) (bndCheck : St → ℕ → List ZK60.Exec.Block.ZClaim → Tr → Except String Unit)
    (bndOpen : (HIn → Dig) → St → ℕ → Dig → List ZK60.Exec.Block.ZClaim → ZK60.Exec.Block.OpeningZk → Tr → Except String Tr) :
    BlockProfV St where
  Seg := ZK60.Exec.Block.Segment
  check := check
  decode s k bytes bnd start := ZK60.Exec.Block.decodeSegment (sgeom s k) bnd start bytes
  paths := paths
  bRoot sg := sg.bRoot
  digest := digest
  bRows := bRows
  bLogN := bLogN
  core H _ k sg t := blockVerifySplit H (Pk k) sg.core t
  bndCheck := bndCheck
  bndOpen H s k root cl sg t := bndOpen H s k root cl sg.inOpen t

section D12aSplit

variable {St : Type} (Pk : ℕ → BlockParams) (sgeom : St → ℕ → ZK60.Exec.Block.SegGeom)
  (check : St → ℕ → Except String Unit) (paths : St → ZK60.Exec.Block.Segment → Except String Unit)
  (digest : St → ℕ → Dig) (bRows bLogN : ℕ → ℕ) (bndCheck : St → ℕ → List ZK60.Exec.Block.ZClaim → Tr → Except String Unit)
  (bndOpen : (HIn → Dig) → St → ℕ → Dig → List ZK60.Exec.Block.ZClaim → ZK60.Exec.Block.OpeningZk → Tr → Except String Tr)

/-- **Every field but the core is `d12aBlockProf`'s**: the split profile is the original with its core replaced. -/
theorem d12aBlockProfSplit_eq :
    d12aBlockProfSplit Pk sgeom check paths digest bRows bLogN bndCheck bndOpen
      = { d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen with
          core := fun H _ k (sg : ZK60.Exec.Block.Segment) t => blockVerifySplit H (Pk k) sg.core t } := rfl

/-- **The split profile's core is `d12aBlockProf`'s**, refusal for refusal, for every argument. -/
theorem d12aBlockProfSplit_mapError (H : HIn → Dig) (s : St) (k : ℕ) (sg : ZK60.Exec.Block.Segment) (t : Tr) :
    ((d12aBlockProfSplit Pk sgeom check paths digest bRows bLogN bndCheck bndOpen).core H s k sg t).mapError (fun _ => ())
      = ((d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen).core H s k sg t).mapError
          (fun _ => ()) :=
  blockVerifySplit_mapError H (Pk k) sg.core t

/-- Acceptance: the split profile's core accepts with `r` exactly when `d12aBlockProf`'s does. -/
theorem d12aBlockProfSplit_ok_iff (H : HIn → Dig) (s : St) (k : ℕ) (sg : ZK60.Exec.Block.Segment) (t : Tr)
    (r : (List ZK60.Exec.Block.ZClaim × List ZK60.Exec.Block.ZClaim) × Tr) :
    (d12aBlockProfSplit Pk sgeom check paths digest bRows bLogN bndCheck bndOpen).core H s k sg t = .ok r
      ↔ (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen).core H s k sg t = .ok r :=
  ok_iff_of_mapError_unit (d12aBlockProfSplit_mapError Pk sgeom check paths digest bRows bLogN bndCheck bndOpen
    H s k sg t) r

end D12aSplit

end ZK60.ProtocolClassify

/-! ## The stage parts, the split evaluation -/

namespace ZK60.Exec.StageFS

open ZK60.Exec ZK60.Exec.Block

section Split

variable (H : HIn → Dig)

/-- **The stage verifier up to the end of its slot loop, the split evaluation**: `stageSlots` over `slotsLoopSplit`. -/
def stageSlotsSplit (P : BlockParams) (m : ℕ) (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2) (core : Core) (t : Tr) :
    Except String (List Fp2 × List SlotRec × Acc × Tr) :=
  let ch := ((absorbRoot H t labA core.aRoot P.aRows P.logCols).absorb H labM core.maskRoot.toList).challengeFp2Vec H m
  match slotsLoopSplit H P (bgaOf ch.1).1 (bgaOf ch.1).2.1 (bgaOf ch.1).2.2 [] 0 core.slots {}
      (absorbRoot H ch.2 labH core.hRoot P.hRows P.logCols) with
  | .ok r => .ok (ch.1, r)
  | .error e => .error e

/-- **The split `stageSlots` is `stageSlots`**, refusal for refusal. -/
theorem stageSlotsSplit_mapError (P : BlockParams) (m : ℕ) (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2) (core : Core)
    (t : Tr) :
    (stageSlotsSplit H P m bgaOf core t).mapError (fun _ => ()) = (stageSlots H P m bgaOf core t).mapError (fun _ => ()) := by
  unfold stageSlotsSplit stageSlots
  dsimp only
  generalize ((absorbRoot H t labA core.aRoot P.aRows P.logCols).absorb H labM core.maskRoot.toList).challengeFp2Vec H m
    = ch
  have h := slotsLoopSplit_mapError H P (bgaOf ch.1).1 (bgaOf ch.1).2.1 (bgaOf ch.1).2.2 [] 0 core.slots {}
    (absorbRoot H ch.2 labH core.hRoot P.hRows P.logCols)
  revert h
  cases slotsLoopSplit H P (bgaOf ch.1).1 (bgaOf ch.1).2.1 (bgaOf ch.1).2.2 [] 0 core.slots {}
      (absorbRoot H ch.2 labH core.hRoot P.hRows P.logCols) <;>
    cases slotsLoop H P (bgaOf ch.1).1 (bgaOf ch.1).2.1 (bgaOf ch.1).2.2 [] 0 core.slots {}
      (absorbRoot H ch.2 labH core.hRoot P.hRows P.logCols) <;>
    intro h <;> simp_all [Except.mapError]

/-- Acceptance: `stageSlotsSplit` accepts with `r` exactly when `stageSlots` does. -/
theorem stageSlotsSplit_ok_iff (P : BlockParams) (m : ℕ) (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2) (core : Core) (t : Tr)
    (r : List Fp2 × List SlotRec × Acc × Tr) :
    stageSlotsSplit H P m bgaOf core t = .ok r ↔ stageSlots H P m bgaOf core t = .ok r :=
  ok_iff_of_mapError_unit (stageSlotsSplit_mapError H P m bgaOf core t) r

end Split

end ZK60.Exec.StageFS

namespace ZK60.Exec.StageV

open ZK60 ZK60.ProtocolClassify ZK60.TokenRun
open ZK60.Exec.Block (Core SlotProof Column Geom Dim Rd Rd.ret Rd.bnd Rd.guard rdBytes rdDig rdU64 rdHiding rdCore
  rdOpt encOpt encCore encHiding CoreCanon CoreShape HidingCanon HidingShape absorbRoot pathsDepth labA labH labM
  BlockParams Hist SlotRec Acc slotsLoop histOf openingChallenges SlotKind Cm Tab SlotDef Claims4 posTag
  mapError_bind_congr mapError_bind_left ok_iff_of_mapError_unit)
open ZK60.Exec.StageCheck (kI)

namespace IncV

variable (V : IncV) (H : HIn → Dig)

/-- **Stage IN-C's slot phase, the split evaluation**: `IncV.slots` over `stSlotsLoopSplit`. -/
def slotsSplit (core : Core) (t : Tr) : Except String (List SlotRec × Acc × Tr) :=
  stSlotsLoopSplit H (V.bp (incCtx V.pub (V.headCh H core t).1)) (incElog V.pub V.geo.bLogN) Fp2.zero Fp2.zero Fp2.zero
    [] 0 core.slots {} (V.slotT H core t)

/-- **`stage_in_c::verify`, the split evaluation**: `IncV.verify` with the slot phase through `slotsSplit`. -/
def verifySplit (epRoot : Dig) (seg : StageSeg) (t : Tr) : Except String ((List Block.ZClaim × Dig) × Tr) :=
  refuseIf (seg.closes.length ≠ 1) "classifier: stage IN-C's segment parts are not the run schedule's" >>= fun _ =>
  pathsDepth "stage IN-C A" V.blk.path 0 seg.core.aOpen.columns >>= fun _ =>
  pathsDepth "stage IN-C H" V.blk.path 0 seg.core.hOpen.columns >>= fun _ =>
  pathsDepth "M" Block.W16R2.maskPath 0 seg.core.maskOpen.columns >>= fun _ =>
  pathsDepth "input token endpoint" V.ed.path 0 (seg.closes.headD ozk0).columns >>= fun _ =>
  optOk seg.bRoot "classifier: stage IN-C's segment carries no B_in root" >>= fun bRoot =>
  V.slotsSplit H seg.core (V.frame H bRoot t) >>= fun r =>
  refuseIf ((r.2.1.fs ++ r.2.1.hostFs).length ≠ V.lay.nFunctionals)
    "token I/O stage IN-C: functional count differs from the declared schedule" >>= fun _ =>
  withPre "stage IN-C M: " (V.maskVerify H seg.core.maskRoot (r.2.1.fs ++ r.2.1.hostFs) seg.core.maskOpen r.2.2)
    >>= fun t5 =>
  V.checkOpening H .a r.2.1.claims.a t5 >>= fun _ =>
  withPre "stage IN-C A: " (V.pcsVerify H .a seg.core.aRoot r.2.1.claims.a seg.core.aOpen t5) >>= fun t6 =>
  V.checkOpening H .h (r.2.1.claims.h ++ [V.lay.logupSumClaim]) t6 >>= fun _ =>
  withPre "stage IN-C H (the LogUp sum claim is part of this opening): "
    (V.pcsVerify H .h seg.core.hRoot (r.2.1.claims.h ++ [V.lay.logupSumClaim]) seg.core.hOpen t6) >>= fun t7 =>
  checkTokenEp H r.2.1.claims.inp V.geo.epDataRows V.pub.epN t7 >>= fun _ =>
  withPre "input token endpoint: " (V.epVerify H epRoot r.2.1.claims.inp (seg.closes.headD ozk0) t7) >>= fun t8 =>
  .ok ((r.2.1.claims.out, bRoot), t8)

/-- **The split slot phase is `IncV.slots`**, refusal for refusal. -/
theorem slotsSplit_mapError (core : Core) (t : Tr) :
    (V.slotsSplit H core t).mapError (fun _ => ()) = (V.slots H core t).mapError (fun _ => ()) := by
  unfold IncV.slotsSplit IncV.slots
  exact stSlotsLoopSplit_mapError H _ _ _ _ _ _ _ _ _ _

/-- Acceptance: `IncV.slotsSplit` accepts with `r` exactly when `IncV.slots` does. -/
theorem slotsSplit_ok_iff (core : Core) (t : Tr) (r : List SlotRec × Acc × Tr) :
    V.slotsSplit H core t = .ok r ↔ V.slots H core t = .ok r :=
  ok_iff_of_mapError_unit (V.slotsSplit_mapError H core t) r

/-- **The split `stage_in_c::verify` is `IncV.verify`**, refusal for refusal. -/
theorem verifySplit_mapError (epRoot : Dig) (seg : StageSeg) (t : Tr) :
    (V.verifySplit H epRoot seg t).mapError (fun _ => ()) = (V.verify H epRoot seg t).mapError (fun _ => ()) := by
  unfold IncV.verifySplit IncV.verify
  refine mapError_bind_congr _ _ _ _ (fun _ _ => ?_)
  refine mapError_bind_congr _ _ _ _ (fun _ _ => ?_)
  refine mapError_bind_congr _ _ _ _ (fun _ _ => ?_)
  refine mapError_bind_congr _ _ _ _ (fun _ _ => ?_)
  refine mapError_bind_congr _ _ _ _ (fun _ _ => ?_)
  refine mapError_bind_congr _ _ _ _ (fun _ _ => ?_)
  exact mapError_bind_left _ _ _ (V.slotsSplit_mapError H _ _)

/-- Acceptance: `IncV.verifySplit` accepts with `r` exactly when `IncV.verify` does. -/
theorem verifySplit_ok_iff (epRoot : Dig) (seg : StageSeg) (t : Tr) (r : (List Block.ZClaim × Dig) × Tr) :
    V.verifySplit H epRoot seg t = .ok r ↔ V.verify H epRoot seg t = .ok r :=
  ok_iff_of_mapError_unit (V.verifySplit_mapError H epRoot seg t) r

end IncV

namespace OutcV

variable (V : OutcV) (H : HIn → Dig)

/-- **`stage_out_c::verify`, the split evaluation**: `OutcV.verify` with the slot phase through
`StageFS.stageSlotsSplit`. -/
def verifySplit (bRoot : Dig) (pending : List Block.ZClaim) (seg : StageSeg) (t : Tr) : Except String Tr :=
  refuseIf (seg.closes.length ≠ 1 ∨ seg.bRoot.isSome = true)
    "classifier: stage OUT-C's segment parts are not the run schedule's" >>= fun _ =>
  pathsDepth "stage OUT-C A" V.blk.path 0 seg.core.aOpen.columns >>= fun _ =>
  pathsDepth "stage OUT-C H" V.blk.path 0 seg.core.hOpen.columns >>= fun _ =>
  pathsDepth "M" Block.W16R2.maskPath 0 seg.core.maskOpen.columns >>= fun _ =>
  pathsDepth "B_out" V.bd.path 0 (seg.closes.headD IncV.ozk0).columns >>= fun _ =>
  StageFS.stageSlotsSplit H V.bp 2 bga seg.core (V.frame H t) >>= fun r =>
  refuseIf ((r.2.2.1.fs ++ r.2.2.1.hostFs).length ≠ V.lay.nFunctionals)
    "token I/O stage OUT-C: functional count differs from the declared schedule" >>= fun _ =>
  withPre "stage OUT-C M: " (V.maskVerify H seg.core.maskRoot (r.2.2.1.fs ++ r.2.2.1.hostFs) seg.core.maskOpen r.2.2.2)
    >>= fun t5 =>
  refuseIf (r.2.2.1.claims.out ≠ []) "classifier stage OUT-C: a claim on an output endpoint (there is none)" >>= fun _ =>
  V.checkOpening H .a r.2.2.1.claims.a t5 >>= fun _ =>
  withPre "stage OUT-C A: " (V.pcsVerify H .a seg.core.aRoot r.2.2.1.claims.a seg.core.aOpen t5) >>= fun t6 =>
  V.checkOpening H .h (r.2.2.1.claims.h ++ [V.lay.logupSumClaim]) t6 >>= fun _ =>
  withPre "stage OUT-C H (the LogUp sum claim is part of this opening): "
    (V.pcsVerify H .h seg.core.hRoot (r.2.2.1.claims.h ++ [V.lay.logupSumClaim]) seg.core.hOpen t6) >>= fun t7 =>
  V.bCheck H (pending ++ r.2.2.1.claims.inp) t7 >>= fun _ =>
  withPre "B_out: " (V.bVerify H bRoot (pending ++ r.2.2.1.claims.inp) (seg.closes.headD IncV.ozk0) t7)

/-- **The split `stage_out_c::verify` is `OutcV.verify`**, refusal for refusal. -/
theorem verifySplit_mapError (bRoot : Dig) (pending : List Block.ZClaim) (seg : StageSeg) (t : Tr) :
    (V.verifySplit H bRoot pending seg t).mapError (fun _ => ())
      = (V.verify H bRoot pending seg t).mapError (fun _ => ()) := by
  unfold OutcV.verifySplit OutcV.verify
  refine mapError_bind_congr _ _ _ _ (fun _ _ => ?_)
  refine mapError_bind_congr _ _ _ _ (fun _ _ => ?_)
  refine mapError_bind_congr _ _ _ _ (fun _ _ => ?_)
  refine mapError_bind_congr _ _ _ _ (fun _ _ => ?_)
  refine mapError_bind_congr _ _ _ _ (fun _ _ => ?_)
  exact mapError_bind_left _ _ _ (StageFS.stageSlotsSplit_mapError H V.bp 2 bga seg.core (V.frame H t))

/-- Acceptance: `OutcV.verifySplit` accepts with `t'` exactly when `OutcV.verify` does. -/
theorem verifySplit_ok_iff (bRoot : Dig) (pending : List Block.ZClaim) (seg : StageSeg) (t t' : Tr) :
    V.verifySplit H bRoot pending seg t = .ok t' ↔ V.verify H bRoot pending seg t = .ok t' :=
  ok_iff_of_mapError_unit (V.verifySplit_mapError H bRoot pending seg t) t'

end OutcV

section InstSplit

variable {Hdr : Type}

/-- **Stage IN-C as the run calls it, the split evaluation**: `incStageV` over `IncV.verifySplit`. -/
def incStageVSplit (V : Hdr → IncV) (G : Hdr → StageGeom) : StageInV (ClsStmt Hdr) where
  Seg := StageSeg
  decode s bytes bnd start := decodeStage (G s.hdr) bnd start bytes
  verify H s seg t := (V s.hdr).verifySplit H s.inRoot seg t

/-- **Stage OUT-C as the run calls it, the split evaluation**: `outcStageV` over `OutcV.verifySplit`. -/
def outcStageVSplit (V : Hdr → ℕ → OutcV) (G : Hdr → StageGeom) : StageOutV (ClsStmt Hdr) where
  Seg := StageSeg
  decode s bytes bnd start := decodeStage (G s.hdr) bnd start bytes
  verify H s seg root pending t := (V s.hdr s.verdict).verifySplit H root pending seg t

/-- **The classify run's verifier with the executable stages, the split evaluation**: `classifyRunV` with the two
stages through `incStageVSplit` and `outcStageVSplit` (the block profile is a parameter, as in the original). -/
def classifyRunVSplit (L : ℕ) (preA preB : Hdr → Except String Unit) (start : (HIn → Dig) → ClsStmt Hdr → Tr)
    (inc : Hdr → IncV) (incG : Hdr → StageGeom) (blk : BlockProfV (ClsStmt Hdr)) (outc : Hdr → ℕ → OutcV)
    (outcG : Hdr → StageGeom) : RunV Hdr :=
  ⟨L, preA, preB, start, incStageVSplit inc incG, blk, outcStageVSplit outc outcG⟩

/-- Every field of `incStageVSplit` but `verify` is `incStageV`'s. -/
theorem incStageVSplit_eq (V : Hdr → IncV) (G : Hdr → StageGeom) :
    incStageVSplit V G = { incStageV V G with
      verify := fun H s (seg : StageSeg) t => (V s.hdr).verifySplit H s.inRoot seg t } := rfl

/-- **`incStageVSplit`'s verifier is `incStageV`'s**, refusal for refusal. -/
theorem incStageVSplit_mapError (V : Hdr → IncV) (G : Hdr → StageGeom) (H : HIn → Dig) (s : ClsStmt Hdr)
    (seg : StageSeg) (t : Tr) :
    ((incStageVSplit V G).verify H s seg t).mapError (fun _ => ())
      = ((incStageV V G).verify H s seg t).mapError (fun _ => ()) :=
  (V s.hdr).verifySplit_mapError H s.inRoot seg t

/-- Acceptance: `incStageVSplit`'s verifier accepts with `r` exactly when `incStageV`'s does. -/
theorem incStageVSplit_ok_iff (V : Hdr → IncV) (G : Hdr → StageGeom) (H : HIn → Dig) (s : ClsStmt Hdr)
    (seg : StageSeg) (t : Tr) (r : (List Block.ZClaim × Dig) × Tr) :
    (incStageVSplit V G).verify H s seg t = .ok r ↔ (incStageV V G).verify H s seg t = .ok r :=
  ok_iff_of_mapError_unit (incStageVSplit_mapError V G H s seg t) r

/-- Every field of `outcStageVSplit` but `verify` is `outcStageV`'s. -/
theorem outcStageVSplit_eq (V : Hdr → ℕ → OutcV) (G : Hdr → StageGeom) :
    outcStageVSplit V G = { outcStageV V G with
      verify := fun H s (seg : StageSeg) root pending t => (V s.hdr s.verdict).verifySplit H root pending seg t } := rfl

/-- **`outcStageVSplit`'s verifier is `outcStageV`'s**, refusal for refusal. -/
theorem outcStageVSplit_mapError (V : Hdr → ℕ → OutcV) (G : Hdr → StageGeom) (H : HIn → Dig) (s : ClsStmt Hdr)
    (seg : StageSeg) (root : Dig) (pending : List Block.ZClaim) (t : Tr) :
    ((outcStageVSplit V G).verify H s seg root pending t).mapError (fun _ => ())
      = ((outcStageV V G).verify H s seg root pending t).mapError (fun _ => ()) :=
  (V s.hdr s.verdict).verifySplit_mapError H root pending seg t

/-- Acceptance: `outcStageVSplit`'s verifier accepts with `t'` exactly when `outcStageV`'s does. -/
theorem outcStageVSplit_ok_iff (V : Hdr → ℕ → OutcV) (G : Hdr → StageGeom) (H : HIn → Dig) (s : ClsStmt Hdr)
    (seg : StageSeg) (root : Dig) (pending : List Block.ZClaim) (t t' : Tr) :
    (outcStageVSplit V G).verify H s seg root pending t = .ok t' ↔ (outcStageV V G).verify H s seg root pending t = .ok t' :=
  ok_iff_of_mapError_unit (outcStageVSplit_mapError V G H s seg root pending t) t'

end InstSplit

end ZK60.Exec.StageV

/-! ## The run -/

namespace ZK60.ProtocolClassify

open ZK60 ZK60.Exec ZK60.TokenRun
open ZK60.Exec.Block (posTag blockVerifySplit blockVerifySplit_mapError BlockParams mapError_bind_congr
  mapError_bind_left ok_iff_of_mapError_unit)

/-- Two `Except` binds agree once the refusal text is forgotten when their first steps do and their continuations do
at every value. -/
theorem mapError_bind_both {ε α β : Type} (x y : Except ε α) (f g : α → Except ε β)
    (hxy : x.mapError (fun _ => ()) = y.mapError (fun _ => ()))
    (hfg : ∀ a, (f a).mapError (fun _ => ()) = (g a).mapError (fun _ => ())) :
    (x >>= f).mapError (fun _ => ()) = (y >>= g).mapError (fun _ => ()) :=
  (mapError_bind_left x y f hxy).trans (mapError_bind_congr _ y f g (fun a _ => hfg a))

/-- **Two segment parts agree once the refusal text is forgotten**: on every hash, statement, segment, binding, start
tag, carry and transcript, one refuses exactly when the other does, and they return the same carry, transcript and end
tag when either accepts. -/
def SegAgree {St : Type} (v w : SegV St) : Prop :=
  ∀ (H : HIn → Dig) (s : St) (bytes : List UInt8) (bnd start : Dig) (cr : Carry) (t : Tr),
    (v.run H s bytes bnd start cr t).mapError (fun _ => ()) = (w.run H s bytes bnd start cr t).mapError (fun _ => ())

section Congr

variable {St : Type}

/-- **One framed segment**: parts that agree give framed segments that agree (the trailer's text may differ). -/
theorem segStep_mapError_congr (v w : SegV St) (h : SegAgree v w) (H : HIn → Dig) (s : St) (bnd : Dig)
    (bytes : List UInt8) (cr : Carry) (t : Tr) :
    (segStep v H s bnd bytes cr t).mapError (fun _ => ()) = (segStep w H s bnd bytes cr t).mapError (fun _ => ()) := by
  unfold segStep
  refine mapError_bind_both _ _ _ _ (h H s bytes bnd (posTag H t) cr t) (fun r => ?_)
  by_cases hc : posTag H r.2.1 = r.2.2 <;> simp [hc, Except.mapError]

/-- **The run of segments**: part lists that agree pointwise give runs that agree, for every segment list. -/
theorem runSegs_mapError_congr (H : HIn → Dig) (s : St) (bnd : Dig) (vs ws : List (SegV St))
    (h : List.Forall₂ SegAgree vs ws) :
    ∀ (bs : List (List UInt8)) (cr : Carry) (t : Tr),
      (runSegs H s bnd vs bs cr t).mapError (fun _ => ()) = (runSegs H s bnd ws bs cr t).mapError (fun _ => ()) := by
  induction h with
  | nil =>
    intro bs cr t
    cases bs <;> rfl
  | @cons v w vs ws hvw _ ih =>
    intro bs cr t
    cases bs with
    | nil => rfl
    | cons b bs =>
      exact mapError_bind_both _ _ _ _ (segStep_mapError_congr v w hvw H s bnd b cr t) (fun r => ih bs r.1 r.2)

/-- Pointwise agreement of two maps over one list. -/
theorem segAgree_forall₂_map {α : Type} (f g : α → SegV St) (h : ∀ a, SegAgree (f a) (g a)) :
    ∀ l : List α, List.Forall₂ SegAgree (l.map f) (l.map g)
  | [] => .nil
  | a :: l => .cons (h a) (segAgree_forall₂_map f g h l)

/-- Pointwise agreement of two concatenations. -/
theorem segAgree_forall₂_append :
    ∀ {l₁ m₁ : List (SegV St)} (l₂ m₂ : List (SegV St)), List.Forall₂ SegAgree l₁ m₁ → List.Forall₂ SegAgree l₂ m₂ →
      List.Forall₂ SegAgree (l₁ ++ l₂) (m₁ ++ m₂)
  | _, _, _, _, .nil, h₂ => h₂
  | _, _, l₂, m₂, .cons hab h₁, h₂ => .cons hab (segAgree_forall₂_append l₂ m₂ h₁ h₂)

/-- **Stage IN-C's segment**: replacing the stage's verifier by one that agrees with it gives a segment that agrees. -/
theorem inSeg_mapError_congr (I : StageInV St)
    (verify' : (HIn → Dig) → St → I.Seg → Tr → Except String ((List ZK60.Exec.Block.ZClaim × Dig) × Tr))
    (h : ∀ H s seg t, (verify' H s seg t).mapError (fun _ => ()) = (I.verify H s seg t).mapError (fun _ => ())) :
    SegAgree (inSeg { I with verify := verify' }) (inSeg I) := by
  intro H s bytes bnd start cr t
  unfold inSeg
  dsimp only
  exact mapError_bind_congr _ _ _ _ (fun d _ => mapError_bind_left _ _ _ (h H s d.1 t))

/-- **A block's segment**: replacing the profile's core by one that agrees with it gives a segment that agrees. -/
theorem blockSeg_mapError_congr (B : BlockProfV St)
    (core' : (HIn → Dig) → St → ℕ → B.Seg → Tr →
      Except String ((List ZK60.Exec.Block.ZClaim × List ZK60.Exec.Block.ZClaim) × Tr))
    (h : ∀ H s k sg t, (core' H s k sg t).mapError (fun _ => ()) = (B.core H s k sg t).mapError (fun _ => ()))
    (k : ℕ) : SegAgree (blockSeg { B with core := core' } k) (blockSeg B k) := by
  intro H s bytes bnd start cr t
  unfold blockSeg blockFrame
  dsimp only
  refine mapError_bind_congr _ _ _ _ (fun _ _ => ?_)
  refine mapError_bind_congr _ _ _ _ (fun d _ => ?_)
  refine mapError_bind_congr _ _ _ _ (fun _ _ => ?_)
  refine mapError_bind_congr _ _ _ _ (fun root _ => ?_)
  exact mapError_bind_left _ _ _ (h H s k d.1 _)

/-- **Stage OUT-C's segment**: replacing the stage's verifier by one that agrees with it gives a segment that
agrees. -/
theorem outSeg_mapError_congr (O : StageOutV St)
    (verify' : (HIn → Dig) → St → O.Seg → Dig → List ZK60.Exec.Block.ZClaim → Tr → Except String Tr)
    (h : ∀ H s seg root pending t,
      (verify' H s seg root pending t).mapError (fun _ => ()) = (O.verify H s seg root pending t).mapError (fun _ => ())) :
    SegAgree (outSeg { O with verify := verify' }) (outSeg O) := by
  intro H s bytes bnd start cr t
  unfold outSeg
  dsimp only
  exact mapError_bind_congr _ _ _ _ (fun d _ => mapError_bind_left _ _ _ (h H s d.1 cr.root cr.pending t))

end Congr

section RunCongr

variable {Hdr : Type}

/-- **The run's parts**: two run verifiers with the same block count whose stage IN-C segments, block segments and
stage OUT-C segments agree have part lists that agree pointwise. -/
theorem parts_segAgree (V V' : RunV Hdr) (hL : V'.L = V.L) (hin : SegAgree (inSeg V'.inC) (inSeg V.inC))
    (hblk : ∀ k, SegAgree (blockSeg V'.blk k) (blockSeg V.blk k)) (hout : SegAgree (outSeg V'.outC) (outSeg V.outC)) :
    List.Forall₂ SegAgree V'.parts V.parts := by
  unfold RunV.parts
  rw [hL]
  exact .cons hin (segAgree_forall₂_append _ _ (segAgree_forall₂_map _ _ hblk _) (.cons hout .nil))

/-- **`verify_classify_run_with`**: two run verifiers with the same block count, pre-header checks and run header,
whose stage IN-C segments, block segments and stage OUT-C segments agree, agree on every statement and receipt once the
refusal text is forgotten. -/
theorem classifyVerifyE_mapError_congr (V V' : RunV Hdr) (hL : V'.L = V.L) (hA : V'.preA = V.preA)
    (hB : V'.preB = V.preB) (hS : V'.start = V.start) (hin : SegAgree (inSeg V'.inC) (inSeg V.inC))
    (hblk : ∀ k, SegAgree (blockSeg V'.blk k) (blockSeg V.blk k)) (hout : SegAgree (outSeg V'.outC) (outSeg V.outC))
    (H : HIn → Dig) (s : ClsStmt Hdr) (segs : List (List UInt8)) :
    (classifyVerifyE V' H s segs).mapError (fun _ => ()) = (classifyVerifyE V H s segs).mapError (fun _ => ()) := by
  have hp := parts_segAgree V V' hL hin hblk hout
  unfold classifyVerifyE
  rw [hA, hB, hS, hL]
  refine mapError_bind_congr _ _ _ _ (fun _ _ => ?_)
  refine mapError_bind_congr _ _ _ _ (fun _ _ => ?_)
  refine mapError_bind_congr _ _ _ _ (fun _ _ => ?_)
  exact mapError_bind_left _ _ _ (runSegs_mapError_congr H s _ _ _ hp _ _ _)

end RunCongr

section D12aSeg

variable {St : Type} (Pk : ℕ → BlockParams) (sgeom : St → ℕ → ZK60.Exec.Block.SegGeom)
  (check : St → ℕ → Except String Unit) (paths : St → ZK60.Exec.Block.Segment → Except String Unit)
  (digest : St → ℕ → Dig) (bRows bLogN : ℕ → ℕ) (bndCheck : St → ℕ → List ZK60.Exec.Block.ZClaim → Tr → Except String Unit)
  (bndOpen : (HIn → Dig) → St → ℕ → Dig → List ZK60.Exec.Block.ZClaim → ZK60.Exec.Block.OpeningZk → Tr → Except String Tr)

/-- **A D12a block's segment, the split evaluation**: block `k`'s segment under `d12aBlockProfSplit` agrees with its
segment under `d12aBlockProf`. -/
theorem d12aBlockProfSplit_segAgree (k : ℕ) :
    SegAgree (blockSeg (d12aBlockProfSplit Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) k)
      (blockSeg (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen) k) :=
  blockSeg_mapError_congr (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheck bndOpen)
    (fun H _ k (sg : ZK60.Exec.Block.Segment) t => blockVerifySplit H (Pk k) sg.core t)
    (fun H s k sg t => d12aBlockProfSplit_mapError Pk sgeom check paths digest bRows bLogN bndCheck bndOpen H s k sg t) k

end D12aSeg

section RunExecSplit

open ZK60.Exec.StageV

variable {Hdr : Type}

/-- **`classifyRunVSplit` is `classifyRunV`**, refusal for refusal, whenever the two block profiles' segments agree. -/
theorem classifyRunVSplit_mapError (L : ℕ) (preA preB : Hdr → Except String Unit)
    (start : (HIn → Dig) → ClsStmt Hdr → Tr) (inc : Hdr → IncV) (incG : Hdr → StageGeom)
    (blk blk' : BlockProfV (ClsStmt Hdr)) (outc : Hdr → ℕ → OutcV) (outcG : Hdr → StageGeom)
    (hblk : ∀ k, SegAgree (blockSeg blk' k) (blockSeg blk k)) (H : HIn → Dig) (s : ClsStmt Hdr)
    (segs : List (List UInt8)) :
    (classifyVerifyE (classifyRunVSplit L preA preB start inc incG blk' outc outcG) H s segs).mapError (fun _ => ())
      = (classifyVerifyE (classifyRunV L preA preB start inc incG blk outc outcG) H s segs).mapError (fun _ => ()) :=
  classifyVerifyE_mapError_congr (classifyRunV L preA preB start inc incG blk outc outcG)
    (classifyRunVSplit L preA preB start inc incG blk' outc outcG) rfl rfl rfl rfl
    (inSeg_mapError_congr (incStageV inc incG)
      (fun H s (seg : StageSeg) t => (inc s.hdr).verifySplit H s.inRoot seg t)
      (fun H s seg t => incStageVSplit_mapError inc incG H s seg t))
    hblk
    (outSeg_mapError_congr (outcStageV outc outcG)
      (fun H s (seg : StageSeg) root pending t => (outc s.hdr s.verdict).verifySplit H root pending seg t)
      (fun H s seg root pending t => outcStageVSplit_mapError outc outcG H s seg root pending t))
    H s segs

/-- Acceptance: `classifyRunVSplit` accepts exactly when `classifyRunV` does, whenever the two block profiles'
segments agree. -/
theorem classifyRunVSplit_ok_iff (L : ℕ) (preA preB : Hdr → Except String Unit)
    (start : (HIn → Dig) → ClsStmt Hdr → Tr) (inc : Hdr → IncV) (incG : Hdr → StageGeom)
    (blk blk' : BlockProfV (ClsStmt Hdr)) (outc : Hdr → ℕ → OutcV) (outcG : Hdr → StageGeom)
    (hblk : ∀ k, SegAgree (blockSeg blk' k) (blockSeg blk k)) (H : HIn → Dig) (s : ClsStmt Hdr)
    (segs : List (List UInt8)) :
    classifyVerifyE (classifyRunVSplit L preA preB start inc incG blk' outc outcG) H s segs = .ok ()
      ↔ classifyVerifyE (classifyRunV L preA preB start inc incG blk outc outcG) H s segs = .ok () :=
  ok_iff_of_mapError_unit (classifyRunVSplit_mapError L preA preB start inc incG blk blk' outc outcG hblk H s segs) ()

end RunExecSplit

/-! ## The installed profile's run, the split evaluation -/

section RunInstU1Split

open ZK60.Exec.StageV
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)

/-- **The installed profile's block profile, the split evaluation**: `shdU1_blockProf` over `d12aBlockProfSplit`. -/
def shdU1_blockProfSplit {Hdr : Type} (tag : MTag) (Pk : ℕ → BlockParams)
    (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (paths : ClsStmt Hdr → Exec.Block.Segment → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig)
    (bndCheck : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit) :=
  d12aBlockProfSplit Pk (shdU1_sgeom Hdr Pk) (vdChk check0) paths digest (fun _ => 38) (fun _ => 14)
    bndCheck (shdU1_bndOpen tag 38)

/-- **The installed profile's run verifier, the split evaluation**: `shdU1_runV` built from `classifyRunVSplit` and
`shdU1_blockProfSplit` (the same `clsStart`, `shdP_incV`, `shdU1_outcV` and geometries). -/
def shdU1_runVSplit {Hdr : Type} (tag : MTag) (key : Option Dig) (domain : List UInt8) (hw : Hdr → ClsHdrW)
    (preA preB : Hdr → Except String Unit) (Rp : ClassifyRunPublicP shieldS0)
    (embDigest : Dig) (embFold : List Fp2 → List Fp2) (bInRow : ℕ)
    (wDigest : Dig) (bOutRow : ℕ)
    (Pk : ℕ → BlockParams)
    (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (paths : ClsStmt Hdr → Exec.Block.Segment → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig)
    (bndCheck : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit) : RunV Hdr :=
  classifyRunVSplit 26 preA preB (clsStart domain key hw)
    (fun _ => shdP_incV tag Rp embDigest embFold bInRow)
    (fun _ => rcIncGeom (shdP_incV tag Rp embDigest embFold bInRow) 28)
    (shdU1_blockProfSplit tag Pk check0 paths digest bndCheck)
    (fun _ v => shdU1_outcV tag Rp wDigest bOutRow v)
    (fun _ => rcOutcGeom (shdU1_outcV tag Rp wDigest bOutRow 0) 28)

variable {Hdr : Type} (tag : MTag) (Pk : ℕ → BlockParams)
  (check0 : ClsStmt Hdr → ℕ → Except String Unit)
  (paths : ClsStmt Hdr → Exec.Block.Segment → Except String Unit)
  (digest : ClsStmt Hdr → ℕ → Dig)
  (bndCheck : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)

/-- **The installed profile's block core, the split evaluation, is `shdU1_blockProf`'s**, refusal for refusal. -/
theorem shdU1_blockProfSplit_mapError (H : HIn → Dig) (s : ClsStmt Hdr) (k : ℕ) (sg : Exec.Block.Segment) (t : Tr) :
    ((shdU1_blockProfSplit tag Pk check0 paths digest bndCheck).core H s k sg t).mapError (fun _ => ())
      = ((shdU1_blockProf tag Pk check0 paths digest bndCheck).core H s k sg t).mapError (fun _ => ()) :=
  blockVerifySplit_mapError H (Pk k) sg.core t

/-- Acceptance: the installed profile's split block core accepts with `r` exactly when `shdU1_blockProf`'s does. -/
theorem shdU1_blockProfSplit_ok_iff (H : HIn → Dig) (s : ClsStmt Hdr) (k : ℕ) (sg : Exec.Block.Segment) (t : Tr)
    (r : (List Exec.Block.ZClaim × List Exec.Block.ZClaim) × Tr) :
    (shdU1_blockProfSplit tag Pk check0 paths digest bndCheck).core H s k sg t = .ok r
      ↔ (shdU1_blockProf tag Pk check0 paths digest bndCheck).core H s k sg t = .ok r :=
  ok_iff_of_mapError_unit (shdU1_blockProfSplit_mapError tag Pk check0 paths digest bndCheck H s k sg t) r

/-- **The installed profile's block segments, the split evaluation, agree with `shdU1_blockProf`'s.** -/
theorem shdU1_blockProfSplit_segAgree (k : ℕ) :
    SegAgree (blockSeg (shdU1_blockProfSplit tag Pk check0 paths digest bndCheck) k)
      (blockSeg (shdU1_blockProf tag Pk check0 paths digest bndCheck) k) :=
  d12aBlockProfSplit_segAgree Pk (shdU1_sgeom Hdr Pk) (vdChk check0) paths digest (fun _ => 38) (fun _ => 14)
    bndCheck (shdU1_bndOpen tag 38) k

/-- **The installed profile's run verifier, the split evaluation, is `shdU1_runV`**: for every argument, one refuses
exactly when the other does (only the refusal text may differ). No hypothesis. -/
theorem shdU1_runVSplit_mapError (key : Option Dig) (domain : List UInt8) (hw : Hdr → ClsHdrW)
    (preA preB : Hdr → Except String Unit) (Rp : ClassifyRunPublicP shieldS0)
    (embDigest : Dig) (embFold : List Fp2 → List Fp2) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (H : HIn → Dig) (s : ClsStmt Hdr) (segs : List (List UInt8)) :
    (classifyVerifyE (shdU1_runVSplit tag key domain hw preA preB Rp embDigest embFold bInRow wDigest bOutRow Pk check0
        paths digest bndCheck) H s segs).mapError (fun _ => ())
      = (classifyVerifyE (shdU1_runV tag key domain hw preA preB Rp embDigest embFold bInRow wDigest bOutRow Pk check0
        paths digest bndCheck) H s segs).mapError (fun _ => ()) :=
  classifyRunVSplit_mapError 26 preA preB (clsStart domain key hw)
    (fun _ => shdP_incV tag Rp embDigest embFold bInRow)
    (fun _ => rcIncGeom (shdP_incV tag Rp embDigest embFold bInRow) 28)
    (shdU1_blockProf tag Pk check0 paths digest bndCheck)
    (shdU1_blockProfSplit tag Pk check0 paths digest bndCheck)
    (fun _ v => shdU1_outcV tag Rp wDigest bOutRow v)
    (fun _ => rcOutcGeom (shdU1_outcV tag Rp wDigest bOutRow 0) 28)
    (shdU1_blockProfSplit_segAgree tag Pk check0 paths digest bndCheck) H s segs

/-- **The installed profile's run verifier, the split evaluation, accepts exactly when `shdU1_runV` does**, for every
argument. No hypothesis. -/
theorem shdU1_runVSplit_ok_iff (key : Option Dig) (domain : List UInt8) (hw : Hdr → ClsHdrW)
    (preA preB : Hdr → Except String Unit) (Rp : ClassifyRunPublicP shieldS0)
    (embDigest : Dig) (embFold : List Fp2 → List Fp2) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (H : HIn → Dig) (s : ClsStmt Hdr) (segs : List (List UInt8)) :
    classifyVerifyE (shdU1_runVSplit tag key domain hw preA preB Rp embDigest embFold bInRow wDigest bOutRow Pk check0
        paths digest bndCheck) H s segs = .ok ()
      ↔ classifyVerifyE (shdU1_runV tag key domain hw preA preB Rp embDigest embFold bInRow wDigest bOutRow Pk check0
        paths digest bndCheck) H s segs = .ok () :=
  ok_iff_of_mapError_unit (shdU1_runVSplit_mapError tag Pk check0 paths digest bndCheck key domain hw preA preB Rp
    embDigest embFold bInRow wDigest bOutRow H s segs) ()

end RunInstU1Split

end ZK60.ProtocolClassify

/-! ## The classify protocol on the split run verifier -/

namespace ZK60.ProtocolClassify

open ZK60 ZK60.Exec

/-- Two `Except` values equal once the refusal text is forgotten give the same verdict. -/
theorem okB_eq_of_mapError_unit {ε α : Type} {x y : Except ε α}
    (h : x.mapError (fun _ => ()) = y.mapError (fun _ => ())) : okB x = okB y := by
  cases x <;> cases y <;> simp_all [Except.mapError, okB]

/-- **The honest prover reads the run verifier only through its block count and its run header.** -/
theorem runProve_congr {Hdr X Coins : Type} (V V' : RunV Hdr) (hL : V'.L = V.L) (hS : V'.start = V.start)
    (P : RunP Hdr X Coins) (adm : X → Prop) (H : HIn → Dig) (root : Dig) (verdict : ℕ) (x : X) (c : Coins) :
    runProve V' P adm H root verdict x c = runProve V P adm H root verdict x c := by
  unfold runProve honestSegs
  rw [hL, hS]

end ZK60.ProtocolClassify

namespace ZK60.ProtocolClassify.RunShapeP

open scoped ENNReal
open ZK60 ZK60.Exec ZK60.TokenRun ZK60.Sound ZK60.Assembly ZK60.StageX ZK60.Exec.Link Code ZK60.RunShape
open ZK60.Exec.StageV (IncV OutcV StageGeom classifyRunV classifyRunVSplit)
open ZK60.Block (BlockShape)

variable {S : BlockShape} {Hdr Salt Coins : Type}

/-- **The radius-`e` classify protocol is a function of its run verifier's acceptance**: two run verifiers with the
same block count and run header that agree once the refusal text is forgotten give the same protocol. -/
theorem classifyProtocolUP_congr (R : ClassifyRunPublicP S) (Lq : ℕ) (V V' : RunV Hdr) (hL : V'.L = V.L)
    (hS : V'.start = V.start)
    (hver : ∀ H s segs,
      (classifyVerifyE V' H s segs).mapError (fun _ => ()) = (classifyVerifyE V H s segs).mapError (fun _ => ()))
    (P : RunP Hdr (S.Tok → ℕ) Coins) (Cin : PlaneCommit (S.Tok → ℕ) (ClsStmt Hdr) Salt) (h64 : 64 ≤ Lq)
    (hr : 8 * Cin.R ≤ Lq) (base : Coins → Salt) (e : ℕ) :
    classifyProtocolUP R Lq V' P Cin h64 hr base e = classifyProtocolUP R Lq V P Cin h64 hr base e := by
  have hp : ∀ {X : Type} (P' : RunP Hdr X Coins), runProve V' P' = runProve V P' := fun P' => by
    funext adm H root verdict x c
    exact runProve_congr V V' hL hS P' adm H root verdict x c
  have hv : ∀ H s segs, okB (classifyVerifyE V' H s segs) = okB (classifyVerifyE V H s segs) :=
    fun H s segs => okB_eq_of_mapError_unit (hver H s segs)
  unfold classifyProtocolUP
  rw [hp]
  simp only [hv]

/-- **The instance with both changes, the split evaluation**: `classifyProtocolUExecP` at `classifyRunVSplit`. -/
noncomputable def classifyProtocolUExecPSplit (R : ClassifyRunPublicP S) (Lq : ℕ) (Lb : ℕ)
    (preA preB : Hdr → Except String Unit) (start : (HIn → Dig) → ClsStmt Hdr → Tr) (inc : Hdr → IncV)
    (incG : Hdr → StageGeom) (blk : BlockProfV (ClsStmt Hdr)) (outc : Hdr → ℕ → OutcV) (outcG : Hdr → StageGeom)
    (P : RunP Hdr (S.Tok → ℕ) Coins) (Cin : PlaneCommit (S.Tok → ℕ) (ClsStmt Hdr) Salt) (h64 : 64 ≤ Lq)
    (hr : 8 * Cin.R ≤ Lq) (base : Coins → Salt) (e : ℕ) : Protocol (QB Lq) Dig Coins (classifyModelP R) :=
  classifyProtocolUP R Lq (classifyRunVSplit Lb preA preB start inc incG blk outc outcG) P Cin h64 hr base e

/-- **The split instance IS `classifyProtocolUExecP`** whenever the two block profiles' segments agree. -/
theorem classifyProtocolUExecPSplit_eq (R : ClassifyRunPublicP S) (Lq : ℕ) (Lb : ℕ)
    (preA preB : Hdr → Except String Unit) (start : (HIn → Dig) → ClsStmt Hdr → Tr) (inc : Hdr → IncV)
    (incG : Hdr → StageGeom) (blk blk' : BlockProfV (ClsStmt Hdr)) (outc : Hdr → ℕ → OutcV)
    (outcG : Hdr → StageGeom) (hblk : ∀ k, SegAgree (blockSeg blk' k) (blockSeg blk k))
    (P : RunP Hdr (S.Tok → ℕ) Coins) (Cin : PlaneCommit (S.Tok → ℕ) (ClsStmt Hdr) Salt) (h64 : 64 ≤ Lq)
    (hr : 8 * Cin.R ≤ Lq) (base : Coins → Salt) (e : ℕ) :
    classifyProtocolUExecPSplit R Lq Lb preA preB start inc incG blk' outc outcG P Cin h64 hr base e
      = classifyProtocolUExecP R Lq Lb preA preB start inc incG blk outc outcG P Cin h64 hr base e :=
  classifyProtocolUP_congr R Lq (classifyRunV Lb preA preB start inc incG blk outc outcG)
    (classifyRunVSplit Lb preA preB start inc incG blk' outc outcG) rfl rfl
    (classifyRunVSplit_mapError Lb preA preB start inc incG blk blk' outc outcG hblk) P Cin h64 hr base e

end ZK60.ProtocolClassify.RunShapeP

namespace ZK60.ProtocolClassify

open scoped ENNReal
open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.TokenRun ZK60.Assembly ZK60.StageX ZK60.RunShape
open Code
open ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.Circuit (gP GF)
open ZK60.Block (BlockShape BlockPublic)
open ZK60.Exec.Block (BlockParams Cm Segment SegGeom)
open ZK60.ProtocolClassify.RunShapeP
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)

section OpenShellU1Split

/-- **The installed profile's production gate on the split run verifier**: `sshU1_productionReadyL_epP_openShell`'s
conclusion for the protocol whose block cores call `blockVerifySplit` and whose stages run `stSlotsLoopSplit` /
`stageSlotsSplit`, from the same premises. -/
theorem sshU1_productionReadyL_epP_openShellSplit {Hdr Coins : Type} [Fintype Coins] [Nonempty Coins]
    [Inhabited Coins]
    (tag : MTag) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64)
    (key : Option Dig) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hw : Hdr → ClsHdrW)
    (hhdrFit : ∀ hd : Hdr,
      64 + ((hw hd).shape.length + (hw hd).params.length + (hw hd).chunk.length + 84) ≤ Lq)
    (preA preB : Hdr → Except String Unit)
    (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (paths : ClsStmt Hdr → Segment → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig)
    (bndCheck : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)
    (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (P : RunP Hdr (shieldS0.Tok → ℕ) Coins)
    (epBase : Coins → EpxSalt 6)
    (site : (shieldS0.Tok → ℕ) → shdP_SiteIdx → Site (QB Lq) Coins shdP_K)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid)
    (hinPub : Rp.inp.Valid)
    (houtPub : Rp.out.Valid)
    (hpol : preA P.hdr = .ok () ∧ preB P.hdr = .ok ())
    (hsegIn : SegComplete (classifyModelP Rp).admissible liftH
      (clsStmtOfP Rp Lq P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag epBase).base)
      P.inC
      (inSeg (shdU1_runV tag key shdU1_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow
        (shdU1_Pk0 tag ioIn ioOut checkOpening Rp) check0 paths digest bndCheck).inC))
    (hsegBlk : ∀ k, k < 26 →
      SegComplete (classifyModelP Rp).admissible liftH
        (clsStmtOfP Rp Lq P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
          (shdP_honestIn (Hdr := Hdr) tag epBase).base)
        (P.blk k)
        (blockSeg (shdU1_runV tag key shdU1_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow
          (shdU1_Pk0 tag ioIn ioOut checkOpening Rp) check0 paths digest bndCheck).blk k))
    (hsegOut : SegComplete (classifyModelP Rp).admissible liftH
      (clsStmtOfP Rp Lq P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag epBase).base)
      P.outC
      (outSeg (shdU1_runV tag key shdU1_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow
        (shdU1_Pk0 tag ioIn ioOut checkOpening Rp) check0 paths digest bndCheck).outC))
    (hk : ∀ x i, (site x i).k ≤ shdP_kOf i)
    (hδ : ∀ x i, (site x i).δ = 0)
    (hcover : ∀ x, (classifyModelP Rp).admissible x → ∀ G c,
      honestSegs
        (shdU1_runV tag key shdU1_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow
          (shdU1_Pk0 tag ioIn ioOut checkOpening Rp) check0 paths digest bndCheck)
        P (liftH G)
        (honestRoot (shdP_cin Hdr tag) Lq (le64_of_le20 hL20) (shdP_hr tag hL20) G x
          ((shdP_honestIn (Hdr := Hdr) tag epBase).base c))
        ((classifySpecP Rp x).getD 0) x c = .error ()
        → ∃ i, (site x i).fires shdP_U G c)
    (hzk : ZeroKnowledge (classifyModelP Rp)
      (classifyProtocolP Rp Lq
        (shdU1_runV tag key shdU1_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow
          (shdU1_Pk0 tag ioIn ioOut checkOpening Rp) check0 paths digest bndCheck)
        P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag epBase).base)
      (ZK60.ZKHonest.refErr ZK60.ZKCount.RunK.kinds)) :
    ProductionReadyL (classifyModelP Rp) (classifyArithP Rp)
      (classifyProtocolUExecPSplit Rp Lq 26 preA preB (clsStart shdU1_runDomain key hw)
        (fun _ => shdP_incV tag Rp embDigest (embFoldL Rp.inp) bInRow)
        (fun _ => rcIncGeom (shdP_incV tag Rp embDigest (embFoldL Rp.inp) bInRow) 28)
        (d12aBlockProfSplit (shdU1_Pk0 tag ioIn ioOut checkOpening Rp)
          (shdU1_sgeom Hdr (shdU1_Pk0 tag ioIn ioOut checkOpening Rp))
          (vdChk check0) paths digest (fun _ => 38) (fun _ => 14) bndCheck (shdU1_bndOpen tag 38))
        (fun _ v => shdU1_outcV tag Rp wDigest bOutRow v)
        (fun _ => rcOutcGeom (shdU1_outcV tag Rp wDigest bOutRow 0) 28)
        P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag epBase).base 768)
      (classifyLeakP Rp) εcTarget εsTarget εsTarget εzkTarget := by
  rw [classifyProtocolUExecPSplit_eq Rp Lq 26 preA preB (clsStart shdU1_runDomain key hw)
    (fun _ => shdP_incV tag Rp embDigest (embFoldL Rp.inp) bInRow)
    (fun _ => rcIncGeom (shdP_incV tag Rp embDigest (embFoldL Rp.inp) bInRow) 28)
    (d12aBlockProf (shdU1_Pk0 tag ioIn ioOut checkOpening Rp)
      (shdU1_sgeom Hdr (shdU1_Pk0 tag ioIn ioOut checkOpening Rp))
      (vdChk check0) paths digest (fun _ => 38) (fun _ => 14) bndCheck (shdU1_bndOpen tag 38))
    (d12aBlockProfSplit (shdU1_Pk0 tag ioIn ioOut checkOpening Rp)
      (shdU1_sgeom Hdr (shdU1_Pk0 tag ioIn ioOut checkOpening Rp))
      (vdChk check0) paths digest (fun _ => 38) (fun _ => 14) bndCheck (shdU1_bndOpen tag 38))
    (fun _ v => shdU1_outcV tag Rp wDigest bOutRow v)
    (fun _ => rcOutcGeom (shdU1_outcV tag Rp wDigest bOutRow 0) 28)
    (d12aBlockProfSplit_segAgree (shdU1_Pk0 tag ioIn ioOut checkOpening Rp)
      (shdU1_sgeom Hdr (shdU1_Pk0 tag ioIn ioOut checkOpening Rp))
      (vdChk check0) paths digest (fun _ => 38) (fun _ => 14) bndCheck (shdU1_bndOpen tag 38))]
  exact sshU1_productionReadyL_epP_openShell tag Lq hL20 hL64 key Rp hR hw hhdrFit preA preB check0 paths digest
    bndCheck ioIn ioOut checkOpening embDigest bInRow wDigest bOutRow P epBase site hV131072
    hweights hinPub houtPub hpol hsegIn hsegBlk hsegOut hk hδ hcover hzk

end OpenShellU1Split

end ZK60.ProtocolClassify

#print axioms ZK60.ProtocolClassify.d12aBlockProfSplit_eq
#print axioms ZK60.ProtocolClassify.d12aBlockProfSplit_mapError
#print axioms ZK60.ProtocolClassify.d12aBlockProfSplit_ok_iff
#print axioms ZK60.Exec.StageFS.stageSlotsSplit_mapError
#print axioms ZK60.Exec.StageFS.stageSlotsSplit_ok_iff
#print axioms ZK60.Exec.StageV.IncV.slotsSplit_mapError
#print axioms ZK60.Exec.StageV.IncV.slotsSplit_ok_iff
#print axioms ZK60.Exec.StageV.IncV.verifySplit_mapError
#print axioms ZK60.Exec.StageV.IncV.verifySplit_ok_iff
#print axioms ZK60.Exec.StageV.OutcV.verifySplit_mapError
#print axioms ZK60.Exec.StageV.OutcV.verifySplit_ok_iff
#print axioms ZK60.Exec.StageV.incStageVSplit_eq
#print axioms ZK60.Exec.StageV.incStageVSplit_mapError
#print axioms ZK60.Exec.StageV.incStageVSplit_ok_iff
#print axioms ZK60.Exec.StageV.outcStageVSplit_eq
#print axioms ZK60.Exec.StageV.outcStageVSplit_mapError
#print axioms ZK60.Exec.StageV.outcStageVSplit_ok_iff
#print axioms ZK60.ProtocolClassify.mapError_bind_both
#print axioms ZK60.ProtocolClassify.segStep_mapError_congr
#print axioms ZK60.ProtocolClassify.runSegs_mapError_congr
#print axioms ZK60.ProtocolClassify.segAgree_forall₂_map
#print axioms ZK60.ProtocolClassify.segAgree_forall₂_append
#print axioms ZK60.ProtocolClassify.inSeg_mapError_congr
#print axioms ZK60.ProtocolClassify.blockSeg_mapError_congr
#print axioms ZK60.ProtocolClassify.outSeg_mapError_congr
#print axioms ZK60.ProtocolClassify.parts_segAgree
#print axioms ZK60.ProtocolClassify.classifyVerifyE_mapError_congr
#print axioms ZK60.ProtocolClassify.d12aBlockProfSplit_segAgree
#print axioms ZK60.ProtocolClassify.classifyRunVSplit_mapError
#print axioms ZK60.ProtocolClassify.classifyRunVSplit_ok_iff
#print axioms ZK60.ProtocolClassify.shdU1_blockProfSplit_mapError
#print axioms ZK60.ProtocolClassify.shdU1_blockProfSplit_ok_iff
#print axioms ZK60.ProtocolClassify.shdU1_blockProfSplit_segAgree
#print axioms ZK60.ProtocolClassify.shdU1_runVSplit_mapError
#print axioms ZK60.ProtocolClassify.shdU1_runVSplit_ok_iff
#print axioms ZK60.ProtocolClassify.okB_eq_of_mapError_unit
#print axioms ZK60.ProtocolClassify.runProve_congr
#print axioms ZK60.ProtocolClassify.RunShapeP.classifyProtocolUP_congr
#print axioms ZK60.ProtocolClassify.RunShapeP.classifyProtocolUExecPSplit_eq
#print axioms ZK60.ProtocolClassify.sshU1_productionReadyL_epP_openShellSplit
