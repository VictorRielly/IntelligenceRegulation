/-
D63 for profile J (`w16b6j-dev-v1`), lane J6, MILESTONE 1, part 1: **J's block verifier, executable**
(`verify_core_joint` and `verify_core_inner`'s compact branch), in the order the Rust has it, over the W16R2 block
verifier's own vocabulary (`ExecBlockVerify.lean`: `Tr`, `Core`, `BlockParams`, `slotStep`), with the compact tower
through J5's executable (`B6bTowerExec.lean`), and the comparison with W16R2's block verifier (the J6 kill line).

Read 2026-12-02 at head 6d8977854 (paths relative to `ops/zkp-mvp/gpu-metal/`; `pb/` = `hashline/src/private_block/`;
nothing there is changed):
* `pb/protocol.rs:4474-4480` (`verify_core_joint`: the /2 test, then `verify_core_inner`, then the refusal of any
  reconstructed sequential claim), `:4493-4565` (`verify_core_inner`: CS-8, CS-1/CS-4, the compact opening present
  exactly at a B6b profile, the legacy A/H openings empty, `M`'s path depth, `absorb_source(A)`, `M`, `β`, `γ`, `α`,
  `absorb_source(H)`, `argument_with_joint`, `mask_verify_tagged`, `finish_claims`, the tower's wire decode,
  `block_compact::verify`), `:173-190` (`logup_sum_claim`: value zero, every part without a point), `:342-346`
  (`finish_claims`);
* `pb/block_compact.rs:46-48` (`revision2`), `:122-128` (`claims`: `split_last`, the trailing LogUp identity),
  `:140-144` (`verify`), `:150-164` (`absorb_source`);
* `wide/row_fold/native/source.rs:181-221` (`SourceClaims::new`: the balance refused unless its value is zero and its
  parts have no point; `eval_claims` of A and of H; the balance as a data claim; `values = [ac values, hc values ++
  [0]]`);
* `pb/argument.rs:1891-1904` (`run_slot_with`: the IO slot selection `SC_IO_IN`/`SC_IO_OUT` when the stage handles the
  lane, and the routing refusal: exactly one private table of the lane, none of the other lane), `:2352-2372` (the
  degenerate refusal, `pb-term`, then per private table either `io.record` (the selected lane's table) or `build_claim`
  pushed to `acc.claims`), `:4197-4208` (`argument_with_joint`);
* `pb/joint_boundary.rs:405` (`handles`), `:425-429` (`record`), `:466-469` (`io_lane`); `pb/layout.rs:998-999`.

**What the verifier is here.** `jBlockVerify` is `verify_core_joint` for block `k` on a decoded frame (`Core`, its
compact opening `b6b`), returning the census records of the IO terminals (slot 21's input, slot 22's output, in slot
order) and the transcript; the census pushes are made by the run (J1's `blockStep`, `pushAll`). The circuit layer is
W16R2's: `define`, the schedule checks, the sumchecks, the terminals, the `M` functionals and `M`'s test are the
SAME functions (`slotStep`, `P.maskVerify` of a W16R2 `BlockParams`). What J changes is modelled concretely:
* `absorbSource`: `absorb_root(label, root, physical lanes, log2 width)`, then the logical rows, the code log, the pads;
* `jSlotStep`: the routing check (`routeCheck`), W16R2's `slotStep`, then the claims of the private tables with the
  selected lane's table RECORDED (`J.record`) instead of pushed (`jSlotClaims`);
* the A/H openings: the legacy openings must be empty; the tower (`towerStep`): the trailing LogUp identity split off
  and refused unless its value is zero and its parts point-free (`balanceOk`), the remaining source-claim checks
  (`srcEval`, abstract: J4's S-g), then J5's `towerVerify` (wire decode, bind on a clone, the first rung (abstract,
  D89), the later chain, the terminal absorb);
* the leftover check: no claim on the IO commitments remains.

Three modelling steps, stated (each changes no verdict and, on acceptance, no transcript):
* the routing check runs on `define`'s output before `slotStep`, which calls `define` again on the same draws (a pure
  function); in the Rust it is the first check of `run_slot_with`, after `define`;
* `io.record`'s refusals (`J.record`: one slice, a log below `2^32`) are checked after `slotStep`'s `pb-term` absorb,
  where the Rust makes them (the claims loop follows `pb-term`);
* the source-claim checks (`claims(lay, ac, hc)`) run before the tower's wire decode; both are pure functions of the
  verifier's values and the frame's bytes. Also: `tower(lay)?` (`absorb_source`, `block_compact.rs:157`) is one flag
  `towerOk`, checked once before the first absorb (it is a function of the layout alone).

**What is proved.**
* `slotStep_withClaims`: W16R2's `slotStep` does not read the accumulator's claims; with other claims it accepts the
  same, with the same record and transcript and the claims pushed onto the other list (THE reason the J slot loop is
  W16R2's).
* `jSlotClaims_ah`: J's routed claims of `A` and `H` are W16R2's.
* `jSlotsLoop_sim`, `jBlockSlots_sim`: **an accepting J slot loop is an accepting W16R2 slot loop** (`slotsLoop`) on
  J's header transcript, with the same records and transcript, and accumulators equal except the IO claims.
* **`jBlockVerify_ok` (the kill-line comparison)**: J's block verifier accepts only if every check of W16R2's
  `blockVerify` other than the A/H openings holds on J's transcript (pre-checks, `M`'s path depth, the slot loop,
  the functional count, `M`), the legacy A/H openings are empty, and the tower accepts on EXACTLY the claim lists
  W16R2 hands its A and H openings (`acc.claims.a` and `acc.claims.h ++ [logupSumClaim]`), bound to the absorbed
  roots; and J's own claims on the IO commitments are empty.
-/
import ZK60Formal.ExecBlockFS
import ZK60Formal.B6bTowerExecSpec
import ZK60Formal.JGeom

set_option autoImplicit false

namespace ZK60.J.Blk

open ZK60.Exec
open ZK60.Exec.Block

/-! ## J's additions to the block verifier -/

/-- A compact source's absorbed shape (`block_compact.rs:156-162`, `Shape::physical_lanes`, `width`,
`logical_rows`, `depth`, `pads`). -/
structure SrcShape where
  lanes : ℕ
  widthLog : ℕ
  dataRows : ℕ
  codeLog : ℕ
  pads : ℕ

/-- `b"b6b-source-data-rows"` (its ASCII bytes, as `ExecBlockVerify.lean` writes W16R2's labels) -/
def labDataRows : List UInt8 :=
  [98, 54, 98, 45, 115, 111, 117, 114, 99, 101, 45, 100, 97, 116, 97, 45, 114, 111, 119, 115]
/-- `b"b6b-source-code-log"` -/
def labCodeLog : List UInt8 := [98, 54, 98, 45, 115, 111, 117, 114, 99, 101, 45, 99, 111, 100, 101, 45, 108, 111, 103]
/-- `b"b6b-source-pads"` -/
def labPads : List UInt8 := [98, 54, 98, 45, 115, 111, 117, 114, 99, 101, 45, 112, 97, 100, 115]

/-- `io_lane` (`joint_boundary.rs:466-469`). -/
def ioLane : Cm → Option Lane
  | .inp => some .input
  | .out => some .output
  | _ => none

/-- `SC_IO_IN`, `SC_IO_OUT` (`layout.rs:998-999`). -/
def scIoIn : ℕ := 21
/-- `SC_IO_OUT` -/
def scIoOut : ℕ := 22

/-- `run_slot_with`'s `selected` (`argument.rs:1895-1899`): the IO slot of a lane the stage handles
(`handles` = the lane has a site, `joint_boundary.rs:405`). -/
def selected (k s : ℕ) : Option Lane :=
  if s = scIoIn ∧ ((Stage.block k).site .input).isSome = true then some .input
  else if s = scIoOut ∧ ((Stage.block k).site .output).isSome = true then some .output
  else none

/-- The routing check (`argument.rs:1900-1903`): exactly one private table of the lane, none of the other lane. -/
def routeOk (ln : Lane) (tabs : List Tab) : Bool :=
  decide ((tabs.filter (fun tb => match tb with
      | .priv p => decide (ioLane p.cm = some ln)
      | _ => false)).length = 1)
    && !tabs.any (fun tb => match tb with
      | .priv p => match ioLane p.cm with
        | some l => decide (l ≠ ln)
        | none => false
      | _ => false)

/-- An `Fp2` as its two raw limbs (J's `Word2`). -/
def w2 (x : Fp2) : Word2 := (x.c0.v.toNat, x.c1.v.toNat)

/-- `coefficient.mul(cd)` on raw limbs: the executable `Fp2::mul`. -/
def mulW (a b : Word2) : Word2 :=
  w2 (Fp2.mul ⟨⟨UInt64.ofNat a.1⟩, ⟨UInt64.ofNat a.2⟩⟩ ⟨⟨UInt64.ofNat b.1⟩, ⟨UInt64.ofNat b.2⟩⟩)

/-- `StageIo::record` of one private table's terminal (`joint_boundary.rs:425-429`; J1's `J.record`). -/
def recordOf (p : Priv) (point : List Fp2) (cd cm value : Fp2) : Option TermClaim :=
  record mulW (p.slices.map fun sc => (sc.1, w2 sc.2)) p.log (point.map w2) (w2 cd) (w2 cm) (w2 value)

/-- **The claims loop of a slot, J's form** (`argument.rs:2361-2372`): per private table, the selected lane's table is
RECORDED, every other table's `build_claim` is pushed as W16R2 pushes it. -/
def jSlotClaims (P : BlockParams) (sel : Option Lane) (rho es terms : List Fp2) :
    List Tab → ℕ → Claims4 → List (Lane × TermClaim) → Except String (Claims4 × List (Lane × TermClaim))
  | [], _, cl, rs => .ok (cl, rs)
  | .priv p :: ts, k, cl, rs =>
    match sel with
    | some ln =>
      if ioLane p.cm = some ln then
        match recordOf p (claimPoint p rho) (oneMinusProd es) (maskCoef es p.extRound) (terms.getD k Fp2.zero) with
        | some tc => jSlotClaims P sel rho es terms ts (k + 1) cl (rs ++ [(ln, tc)])
        | none => .error "joint boundary: terminal record"
      else jSlotClaims P sel rho es terms ts (k + 1)
        (cl.push p.cm (buildClaim P p (claimPoint p rho) (oneMinusProd es) (maskCoef es p.extRound)
          (terms.getD k Fp2.zero))) rs
    | none => jSlotClaims P sel rho es terms ts (k + 1)
        (cl.push p.cm (buildClaim P p (claimPoint p rho) (oneMinusProd es) (maskCoef es p.extRound)
          (terms.getD k Fp2.zero))) rs
  | _ :: ts, k, cl, rs => jSlotClaims P sel rho es terms ts k cl rs

/-- `Vec::split_last` (the trailing element and the rest). -/
def splitLast {α : Type} (l : List α) : Option (List α × α) := l.getLast?.map fun x => (l.dropLast, x)

/-- `SourceClaims::new`'s balance check (`source.rs:188-190`): value zero, every part without a point. -/
def balanceOk (z : ZClaim) : Bool := decide (z.value = Fp2.zero) && z.parts.all (fun p => p.point.isEmpty)

/-- The legacy A/H opening is empty (`protocol.rs:4519-4522`). -/
def legacyEmpty (o : OpeningZk) : Bool := o.groupVecs.isEmpty && o.proxVec.isEmpty && o.columns.isEmpty

/-- **J's block verifier's parameters**: W16R2's `BlockParams` `P` (the circuit layer, unchanged: shape checks,
geometry, `define`, the draws, the functional count, `M`'s test and path depth, the LogUp identity), the /2 flag, the
compact sources' absorbed shapes, the tower's constructibility, the source-claim checks beyond the balance (`srcEval`,
abstract), and the tower: J5's configuration, Merkle tags and first rung (abstract, D89) per source-claim set. -/
structure JParams (SrcC FP : Type) where
  P : BlockParams
  revision2 : Bool
  srcA : SrcShape
  srcH : SrcShape
  towerOk : Bool
  srcEval : List ZClaim → List ZClaim → ZClaim → Option SrcC
  cfg : ZK60.B6b.TowerExec.BlockCfg
  tags : ZK60.B6b.TowerExec.Role → MTag
  first : SrcC → ZK60.B6b.TowerExec.FirstBlock FP

section Verify

variable (H : HIn → Dig)

/-- `absorb_source` at a B6b profile (`block_compact.rs:150-164`). -/
def absorbSource (t : Tr) (label : List UInt8) (root : Dig) (s : SrcShape) : Tr :=
  (((absorbRoot H t label root s.lanes s.widthLog).absorbU64 H labDataRows (UInt64.ofNat s.dataRows)).absorbU64 H
    labCodeLog (UInt64.ofNat s.codeLog)).absorbU64 H labPads (UInt64.ofNat s.pads)

/-- The routing check on `define`'s output (`argument.rs:1900-1903`). -/
def routeCheck (P : BlockParams) (k s : ℕ) (hist : Hist) (t : Tr) : Except String Unit :=
  match selected k s with
  | some ln =>
    match P.define s hist (t.challengeFp2Vec H (P.draws s)).1 with
    | .ok df => if routeOk ln df.tabs then .ok () else .error "joint boundary: unexpected block terminal layout"
    | .error e => .error e
  | none => .ok ()

/-- **One slot, J's form** (`run_slot_with` with the joint handle, verifier side). -/
def jSlotStep (P : BlockParams) (k s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc) (t : Tr) :
    Except String (SlotRec × Acc × List (Lane × TermClaim) × Tr) := do
  routeCheck H P k s hist t
  let (r, acc', t') ← slotStep H P s hist sp acc t
  let df ← P.define s hist r.draws
  let (cl, recs) ← jSlotClaims P (selected k s) r.rho r.es r.terms df.tabs 0 acc.claims []
  pure (r, { acc' with claims := cl }, recs, t')

/-- **`argument_with_joint`'s slot loop**: the slots in order, the census records growing. -/
def jSlotsLoop (P : BlockParams) (k : ℕ) (b g a : Fp2) :
    List SlotRec → ℕ → List SlotProof → Acc → List (Lane × TermClaim) → Tr →
      Except String (List SlotRec × Acc × List (Lane × TermClaim) × Tr)
  | recs, _, [], acc, ios, t => .ok (recs, acc, ios, t)
  | recs, s, sp :: sps, acc, ios, t =>
    match jSlotStep H P k s (histOf b g a recs) sp acc t with
    | .error e => .error e
    | .ok (r, acc', new, t') => jSlotsLoop P k b g a (recs ++ [r]) (s + 1) sps acc' (ios ++ new) t'

/-- J's header: `absorb_source(A)`, `M`, then `β`, `γ`, `α` (`protocol.rs:4528-4532`). -/
def jPreA {SrcC FP : Type} (J : JParams SrcC FP) (core : Core) (t : Tr) : Tr :=
  (absorbSource H t labA core.aRoot J.srcA).absorb H labM core.maskRoot.toList

/-- J's LogUp challenges. -/
def jBga {SrcC FP : Type} (J : JParams SrcC FP) (core : Core) (t : Tr) : (Fp2 × Fp2 × Fp2) × Tr :=
  let b := (jPreA H J core t).challengeFp2 H
  let g := b.2.challengeFp2 H
  let a := g.2.challengeFp2 H
  ((b.1, g.1, a.1), a.2)

/-- The transcript entering slot 0: after `β`, `γ`, `α`, `absorb_source(H)` (`protocol.rs:4536`). -/
def jHdr {SrcC FP : Type} (J : JParams SrcC FP) (core : Core) (t : Tr) : Tr :=
  absorbSource H (jBga H J core t).2 labH core.hRoot J.srcH

/-- **J's block, up to the end of its slot loop**: the header, then `argument_with_joint`'s loop. -/
def jBlockSlots {SrcC FP : Type} (J : JParams SrcC FP) (k : ℕ) (core : Core) (t : Tr) :
    Except String ((Fp2 × Fp2 × Fp2) × List SlotRec × Acc × List (Lane × TermClaim) × Tr) :=
  let bga := (jBga H J core t).1
  match jSlotsLoop H J.P k bga.1 bga.2.1 bga.2.2 [] 0 core.slots {} [] (jHdr H J core t) with
  | .ok r => .ok (bga, r)
  | .error e => .error e

/-- **The compact A/H opening** (`block_compact::claims` then `verify`): the trailing LogUp identity split off and
checked, the other source-claim checks, then J5's `towerVerify` on the roots, the A values and the H values with the
balance's zero. -/
def towerStep {SrcC FP : Type} (J : JParams SrcC FP) (aRoot hRoot : Dig) (ac hc : List ZClaim) (bytes : List UInt8)
    (t : Tr) : Option Tr := do
  let (hs, bal) ← splitLast hc
  guard (balanceOk bal = true)
  let sc ← J.srcEval ac hs bal
  ZK60.B6b.TowerExec.towerVerify H J.tags J.cfg (J.first sc) t aRoot hRoot (ac.map ZClaim.value)
    (hs.map ZClaim.value ++ [Fp2.zero]) bytes

/-- **J's block verifier** (`verify_core_joint`, `protocol.rs:4474-4480`, with `verify_core_inner`'s compact branch
inlined), on block `k`'s decoded frame: the census records it made and the transcript after it, or `none`. -/
def jBlockVerify {SrcC FP : Type} (J : JParams SrcC FP) (k : ℕ) (core : Core) (b6b : Option (List UInt8)) (t : Tr) :
    Option (List (Lane × TermClaim) × Tr) := do
  guard (J.revision2 = true)
  guard (J.P.preChecks.toBool = true)
  let bytes ← b6b
  guard (legacyEmpty core.aOpen = true ∧ legacyEmpty core.hOpen = true)
  guard ((pathsDepth "M" J.P.maskPath 0 core.maskOpen.columns).toBool = true)
  guard (J.towerOk = true)
  let (_, _, acc, ios, t) ← (jBlockSlots H J k core t).toOption
  guard ((acc.fs ++ acc.hostFs).length = J.P.nFunctionals)
  let t ← (J.P.maskVerify H core.maskRoot (acc.fs ++ acc.hostFs) core.maskOpen t).toOption
  let t ← towerStep H J core.aRoot core.hRoot acc.claims.a (acc.claims.h ++ [J.P.logupSumClaim]) bytes t
  guard (acc.claims.inp.isEmpty = true ∧ acc.claims.out.isEmpty = true)
  pure (ios, t)

end Verify

/-! ## The slot loop is W16R2's -/

section Sim

variable (H : HIn → Dig)

theorem ex_bind_intro {ε α β : Type} {e : Except ε α} {f : α → Except ε β} {a : α} {b : β}
    (he : e = .ok a) (hf : f a = .ok b) : (e >>= f) = .ok b := by
  rw [he]
  exact hf

/-- **W16R2's `slotStep` does not read the accumulator's claims**: run with the claims replaced by `c`, an accepting
slot accepts with the same record and transcript, and its claims are the same pushes onto `c`. -/
theorem slotStep_withClaims (P : BlockParams) (s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc) (t : Tr)
    (r : SlotRec) (a : Acc) (t' : Tr) (c : Claims4) (h : slotStep H P s hist sp acc t = .ok (r, a, t')) :
    ∃ df, P.define s hist r.draws = .ok df ∧ a.claims = slotClaims P r.rho r.es r.terms df.tabs 0 acc.claims
      ∧ slotStep H P s hist sp { acc with claims := c } t
        = .ok (r, { a with claims := slotClaims P r.rho r.es r.terms df.tabs 0 c }, t') := by
  unfold slotStep at h ⊢
  obtain ⟨df, hdf, h⟩ := ex_bind_ok h
  obtain ⟨u1, hu1, h⟩ := ex_bind_ok h
  obtain ⟨u2, hu2, h⟩ := ex_bind_ok h
  obtain ⟨u3, hu3, h⟩ := ex_bind_ok h
  obtain ⟨claimed, hcl, h⟩ := ex_bind_ok h
  obtain ⟨fr, hfr, h⟩ := ex_bind_ok h
  obtain ⟨fin, rhoFull⟩ := fr
  obtain ⟨vals, hvals, h⟩ := ex_bind_ok h
  obtain ⟨u4, hu4, h⟩ := ex_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  refine ⟨df, hdf, rfl, ?_⟩
  refine ex_bind_intro hdf ?_
  refine ex_bind_intro hu1 ?_
  refine ex_bind_intro hu2 ?_
  refine ex_bind_intro hu3 ?_
  refine ex_bind_intro hcl ?_
  refine ex_bind_intro hfr ?_
  refine ex_bind_intro hvals ?_
  refine ex_bind_intro hu4 ?_
  rfl

theorem claims4_push_a (c : Claims4) (cm : Cm) (z : ZClaim) (h : cm ≠ .a) : (c.push cm z).a = c.a := by
  cases cm <;> first | exact absurd rfl h | rfl

theorem claims4_push_h (c : Claims4) (cm : Cm) (z : ZClaim) (h : cm ≠ .h) : (c.push cm z).h = c.h := by
  cases cm <;> first | exact absurd rfl h | rfl

theorem claims4_push_ah (c c' : Claims4) (cm : Cm) (z : ZClaim) (ha : c.a = c'.a) (hh : c.h = c'.h) :
    (c.push cm z).a = (c'.push cm z).a ∧ (c.push cm z).h = (c'.push cm z).h := by
  cases cm <;> simp only [Claims4.push, ha, hh] <;> exact ⟨trivial, trivial⟩

theorem ioLane_ne_a {cm : Cm} {ln : Lane} (h : ioLane cm = some ln) : cm ≠ .a ∧ cm ≠ .h := by
  cases cm <;> simp_all [ioLane]

/-- **J's routed claims of `A` and `H` are W16R2's**: the recorded tables are IO tables, and every other table is
pushed as W16R2 pushes it. -/
theorem jSlotClaims_ah (P : BlockParams) (sel : Option Lane) (rho es terms : List Fp2) :
    ∀ (tabs : List Tab) (k : ℕ) (cJ cW : Claims4) (rs : List (Lane × TermClaim)) (cl : Claims4)
      (rs' : List (Lane × TermClaim)), jSlotClaims P sel rho es terms tabs k cJ rs = .ok (cl, rs') →
      cJ.a = cW.a → cJ.h = cW.h →
      cl.a = (slotClaims P rho es terms tabs k cW).a ∧ cl.h = (slotClaims P rho es terms tabs k cW).h
  | [], k, cJ, cW, rs, cl, rs', h, ha, hh => by
    simp only [jSlotClaims, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨ha, hh⟩
  | .priv p :: ts, k, cJ, cW, rs, cl, rs', h, ha, hh => by
    simp only [jSlotClaims] at h
    simp only [slotClaims]
    rcases sel with _ | ln
    · have hp := claims4_push_ah cJ cW p.cm
        (buildClaim P p (claimPoint p rho) (oneMinusProd es) (maskCoef es p.extRound) (terms.getD k Fp2.zero)) ha hh
      exact jSlotClaims_ah P none rho es terms ts (k + 1) _ _ rs cl rs' h hp.1 hp.2
    · simp only at h
      split_ifs at h with hl
      · split at h
        · obtain ⟨hna, hnh⟩ := ioLane_ne_a hl
          exact jSlotClaims_ah P (some ln) rho es terms ts (k + 1) cJ _ _ cl rs' h
            (by rw [ha, claims4_push_a _ _ _ hna]) (by rw [hh, claims4_push_h _ _ _ hnh])
        · cases h
      · have hp := claims4_push_ah cJ cW p.cm
          (buildClaim P p (claimPoint p rho) (oneMinusProd es) (maskCoef es p.extRound) (terms.getD k Fp2.zero)) ha hh
        exact jSlotClaims_ah P (some ln) rho es terms ts (k + 1) _ _ rs cl rs' h hp.1 hp.2
  | .eq pt st :: ts, k, cJ, cW, rs, cl, rs', h, ha, hh => by
    simp only [jSlotClaims] at h
    simp only [slotClaims]
    exact jSlotClaims_ah P sel rho es terms ts k cJ cW rs cl rs' h ha hh
  | .pub v :: ts, k, cJ, cW, rs, cl, rs', h, ha, hh => by
    simp only [jSlotClaims] at h
    simp only [slotClaims]
    exact jSlotClaims_ah P sel rho es terms ts k cJ cW rs cl rs' h ha hh

/-- An accepting J slot, decomposed: the routing check, W16R2's `slotStep`, `define` again, the routed claims. -/
theorem jSlotStep_ok (P : BlockParams) (k s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc) (t : Tr) (r : SlotRec)
    (a : Acc) (new : List (Lane × TermClaim)) (t' : Tr) (h : jSlotStep H P k s hist sp acc t = .ok (r, a, new, t')) :
    routeCheck H P k s hist t = .ok () ∧ ∃ a1 df cl, slotStep H P s hist sp acc t = .ok (r, a1, t')
      ∧ P.define s hist r.draws = .ok df
      ∧ jSlotClaims P (selected k s) r.rho r.es r.terms df.tabs 0 acc.claims [] = .ok (cl, new)
      ∧ a = { a1 with claims := cl } := by
  unfold jSlotStep at h
  obtain ⟨u, hu, h⟩ := ex_bind_ok h
  obtain ⟨⟨r1, a1, t1⟩, hs, h⟩ := ex_bind_ok h
  obtain ⟨df, hdf, h⟩ := ex_bind_ok h
  obtain ⟨⟨cl, recs⟩, hcl, h⟩ := ex_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  exact ⟨hu, a1, df, cl, hs, hdf, hcl, rfl⟩

/-- **An accepting J slot loop is an accepting W16R2 slot loop** from the same state: the same slot records and the
same transcript; the accumulators agree on every field but the claims, and on the claims of `A` and `H`. -/
theorem jSlotsLoop_sim (P : BlockParams) (k : ℕ) (b g a : Fp2) :
    ∀ (sps : List SlotProof) (recs : List SlotRec) (s : ℕ) (accJ accW : Acc) (ios : List (Lane × TermClaim))
      (t : Tr)
      (recs' : List SlotRec) (accJ' : Acc) (ios' : List (Lane × TermClaim)) (t' : Tr),
      jSlotsLoop H P k b g a recs s sps accJ ios t = .ok (recs', accJ', ios', t') →
      accJ = { accW with claims := accJ.claims } → accJ.claims.a = accW.claims.a → accJ.claims.h = accW.claims.h →
      ∃ accW', slotsLoop H P b g a recs s sps accW t = .ok (recs', accW', t')
        ∧ accJ' = { accW' with claims := accJ'.claims } ∧ accJ'.claims.a = accW'.claims.a
        ∧ accJ'.claims.h = accW'.claims.h
  | [], recs, s, accJ, accW, ios, t, recs', accJ', ios', t', h, he, ha, hh => by
    simp only [jSlotsLoop, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, -, rfl⟩ := h
    exact ⟨accW, rfl, he, ha, hh⟩
  | sp :: sps, recs, s, accJ, accW, ios, t, recs', accJ', ios', t', h, he, ha, hh => by
    simp only [jSlotsLoop] at h
    split at h
    · cases h
    · rename_i r aJ1 new t1 hstep
      obtain ⟨-, a1, df, cl, hs, hdf, hcl, rfl⟩ := jSlotStep_ok H P k s _ sp accJ t r aJ1 new t1 hstep
      rw [he] at hs
      obtain ⟨df', hdf', -, hsW⟩ := slotStep_withClaims H P s _ sp _ t r a1 t1 accW.claims hs
      rw [hdf] at hdf'
      cases hdf'
      have hsW' : slotStep H P s (histOf b g a recs) sp accW t
          = .ok (r, { a1 with claims := slotClaims P r.rho r.es r.terms df.tabs 0 accW.claims }, t1) := hsW
      have hah := jSlotClaims_ah P (selected k s) r.rho r.es r.terms df.tabs 0 accJ.claims accW.claims [] cl new hcl
        ha hh
      obtain ⟨accW', hW, he', ha', hh'⟩ := jSlotsLoop_sim P k b g a sps (recs ++ [r]) (s + 1)
        { a1 with claims := cl } { a1 with claims := slotClaims P r.rho r.es r.terms df.tabs 0 accW.claims }
        (ios ++ new) t1 recs' accJ' ios' t' h rfl hah.1 hah.2
      refine ⟨accW', ?_, he', ha', hh'⟩
      simp only [slotsLoop, hsW']
      exact hW

/-- **J's block up to its slot loop is W16R2's slot loop on J's header transcript**: an accepting `jBlockSlots`
gives an accepting `slotsLoop` from `jHdr` with the LogUp challenges `jBga`, the same records and transcript, and an
accumulator agreeing with J's on every field but the claims, and on the claims of `A` and `H`. -/
theorem jBlockSlots_sim {SrcC FP : Type} (J : JParams SrcC FP) (k : ℕ) (core : Core) (t : Tr)
    (bga : Fp2 × Fp2 × Fp2) (recs : List SlotRec) (accJ : Acc) (ios : List (Lane × TermClaim)) (t' : Tr)
    (h : jBlockSlots H J k core t = .ok (bga, recs, accJ, ios, t')) :
    bga = (jBga H J core t).1 ∧ ∃ accW, slotsLoop H J.P bga.1 bga.2.1 bga.2.2 [] 0 core.slots {} (jHdr H J core t)
        = .ok (recs, accW, t') ∧ accJ = { accW with claims := accJ.claims } ∧ accJ.claims.a = accW.claims.a
        ∧ accJ.claims.h = accW.claims.h := by
  unfold jBlockSlots at h
  dsimp only at h
  split at h
  · rename_i res hloop
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, ?_⟩
    exact jSlotsLoop_sim H J.P k _ _ _ core.slots [] 0 {} {} [] _ recs accJ ios t' hloop rfl rfl rfl
  · cases h

theorem except_toBool_ok {ε α : Type} {e : Except ε α} (h : e.toBool = true) : ∃ a, e = .ok a := by
  cases e with
  | error _ => cases h
  | ok a => exact ⟨a, rfl⟩

theorem except_toOption_some {ε α : Type} {e : Except ε α} {a : α} (h : e.toOption = some a) : e = .ok a := by
  cases e with
  | error _ => cases h
  | ok a' =>
    simp only [Except.toOption, Option.some.injEq] at h
    rw [h]

/-- **The J6 kill-line comparison.** J's block verifier accepts (records `ios`, transcript `t'`) only if:
the /2 flag; W16R2's pre-checks; the compact opening is present and the legacy A/H openings are empty; `M`'s paths
have its tree's depth; the tower is constructible; **W16R2's slot loop accepts** on J's header transcript with J's
LogUp challenges, giving W16R2's accumulator `acc`; W16R2's functional count holds; **W16R2's `M` test accepts** on
`acc`'s functionals; **the tower accepts on exactly the claim lists W16R2 hands its A and H openings**
(`acc.claims.a`, `acc.claims.h ++ [logupSumClaim]`) and on the two absorbed roots; and J's own accumulator (equal to
`acc` but for its IO claims) has no claim left on the IO commitments. So every check of W16R2's `blockVerify` except
its two A/H openings holds, and those two are replaced by one tower on the same claims. -/
theorem jBlockVerify_ok {SrcC FP : Type} (J : JParams SrcC FP) (k : ℕ) (core : Core) (b6b : Option (List UInt8))
    (t : Tr) (ios : List (Lane × TermClaim)) (t' : Tr) (h : jBlockVerify H J k core b6b t = some (ios, t')) :
    J.revision2 = true ∧ J.P.preChecks = .ok () ∧ legacyEmpty core.aOpen = true ∧ legacyEmpty core.hOpen = true
      ∧ (∃ u, pathsDepth "M" J.P.maskPath 0 core.maskOpen.columns = .ok u) ∧ J.towerOk = true
      ∧ ∃ bytes recs accJ acc t4 t5, b6b = some bytes
        ∧ jBlockSlots H J k core t = .ok ((jBga H J core t).1, recs, accJ, ios, t4)
        ∧ slotsLoop H J.P (jBga H J core t).1.1 (jBga H J core t).1.2.1 (jBga H J core t).1.2.2 [] 0 core.slots {}
            (jHdr H J core t) = .ok (recs, acc, t4)
        ∧ accJ = { acc with claims := accJ.claims } ∧ accJ.claims.a = acc.claims.a ∧ accJ.claims.h = acc.claims.h
        ∧ (acc.fs ++ acc.hostFs).length = J.P.nFunctionals
        ∧ J.P.maskVerify H core.maskRoot (acc.fs ++ acc.hostFs) core.maskOpen t4 = .ok t5
        ∧ towerStep H J core.aRoot core.hRoot acc.claims.a (acc.claims.h ++ [J.P.logupSumClaim]) bytes t5 = some t'
        ∧ accJ.claims.inp = [] ∧ accJ.claims.out = [] := by
  unfold jBlockVerify at h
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

/-- **A census record carries the W16R2 IO claim's data part, its `cm` and its value** (`record`, `joint_boundary.rs:
425-429`, against `build_claim`, `argument.rs:2369`): the table has one slice `(off, coefficient)`, and the record is
that slice's part (`coefficient·cd` at the claim point), the terminal's `cm` and the terminal; the two mask parts of
W16R2's claim are not recorded (J's mask pair is the census site's, on J's row 27). -/
theorem recordOf_some (P : BlockParams) (p : Priv) (point : List Fp2) (cd cm value : Fp2) (tc : TermClaim)
    (h : recordOf p point cd cm value = some tc) :
    ∃ off coefficient, p.slices = [(off, coefficient)] ∧ p.log < 2 ^ 32
      ∧ tc = { offset := off, logSize := p.log, coef := mulW (w2 coefficient) (w2 cd), point := point.map w2,
               mask := w2 cm, value := w2 value }
      ∧ (buildClaim P p point cd cm value).parts.head? = some ⟨off, p.log, coefficient.mul cd, point⟩
      ∧ (buildClaim P p point cd cm value).value = value := by
  unfold recordOf at h
  cases hs : p.slices with
  | nil =>
    rw [hs] at h
    simp [record] at h
  | cons x xs =>
    cases xs with
    | nil =>
      rw [hs] at h
      obtain ⟨off, c⟩ := x
      by_cases hlog : p.log < 2 ^ 32
      · simp only [List.map_cons, List.map_nil, record, hlog, ↓reduceIte, Option.some.injEq] at h
        refine ⟨off, c, rfl, hlog, h.symm, ?_, rfl⟩
        simp [buildClaim, hs]
      · simp [record] at h
        exact absurd h.1 (by simpa using hlog)
    | cons y ys =>
      rw [hs] at h
      simp [record] at h

end Sim

end ZK60.J.Blk
