/-
D102 step 7, lane J7 closure, FINDING 10 ruled (a-additive): **the installed receipt verifier with its entry transcript
computed at the oracle**, and J's run schedule `JRt` at the installed record (step 1 of the `hBr` plan).

The installed model's `WireVerify.verifyReceipt H V` starts the run from `V.entry.transcript`, a PUBLIC CONSTANT, while
the deployed verifier (`verify_classify_run_with`, `let mut tr = st.transcript()?`) computes it at the hash from the
statement: the keyed tagged transcript followed by the header's eight absorbs, `RunAbsHdr.clsStart domain key hw H s`.
`JRt.hstart` asks exactly that at every oracle, so it cannot be met by a constant. The fix is additive (no existing file
changed): the same verifier, its entry replaced by one computed at `H`.

* `withEntry V e` (`V` with entry `e`), **`verifyReceiptH H V eH`** (`verifyReceipt H (withEntry V (eH H))`), `iEH eH`
  (the retyped entry at the oracle), **`entryAt base domain key hw s H`** (`base` with transcript
  `some (clsStart domain key hw H s)`: the deployed `st.transcript()`);
* **`verifyReceiptH_entryAt`**: at a fixed oracle `H`, `verifyReceipt H V` with `V.entry = entryAt … H` IS
  `verifyReceiptH H V (entryAt …)` (the form a J8 / J9 instance at a fixed oracle meets);
* **`iEH_transcript`** (the entry's transcript at the oracle IS `clsStart` at `liftH G`, by `rfl`);
* the adapter projections ignore the entry: `iR_withEntry`, `iB_withEntry`, `iI_withEntry`, `iBT_withEntry`,
  `iJT_withEntry` (`rfl`);
* **`verifyReceiptH_adapt`** (`AccT.verifyReceipt_adapt` at `withEntry`: an accepted `verifyReceiptH` is J's
  `RunAcc` at `(iEH eH, iR V Ic, iB V, iI V, iBT V, iJT V)`);
* **`jRtI`**: `JRt key domain L (iEH (entryAt …)) (iR V Ic) (iI V)` at `Vi := V.input` (twin of `JRunInst.jRtInst`):
  header `clsHdrOf hw s` (`hstart` from `jHdr_start`, no premise), `bind_root` and the `pb-run-*` absorbs from the
  installed record (`RunPub.runStepsPub_bindRoot` / `_absorbStage`, `rfl`), IN-C's operations from
  `JRunInst.jInc_ops` at the installed stage record (`jIncVerify H V.input V.tokenRoot`, whose returned binding root
  `JRt.hin` does not read). Premises: only the header's fit `hhf` and `2^20 <= L` (as `jRtInst`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the trivial header words (`fxW`) the entry computed at the oracle has
transcript `some (clsStart …)` at EVERY oracle (`fxAt_some`); failure fixture `fxConst_fail`: no constant transcript
`t` equals the deployed start at every oracle: at the constant oracles `zeroDig` and `fxD1` (`fxD1_ne`) the starts'
states are those constants (`fxStart_state`), so the starts differ (`fxStart_ne`) and a constant entry cannot equal
both (FINDING 10, evaluated).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RelInst
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.AccT
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.B6b.TowerExec (BlockSrc SiteJ)
open ZK60.ProtocolClassify (RtPart RtInc ClsHdrW ClsStmt clsStart clsHdrOf)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (Layout PublicInstance verifyReceipt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunPub (runStepsPub stageStepsPub wireBlockTowerPub wireJointTowerPub
  runStepsPub_bindRoot runStepsPub_absorbStage)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (SigJ adaptE adaptR adaptI adaptJT jDecInI gIn)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AccT (verifyReceipt_adapt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (iE iR iB iI iBT iJT)
open private stageSteps from ZK60Formal.Lib.SegmentRun.JHonest.WireVerify

/-! ## 1. The verifier with its entry computed at the oracle -/

section Def

variable {PB : Type}

/-- `V` with its entry replaced. -/
def withEntry (V : PublicInstance PB) (e : Entry (Layout PB)) : PublicInstance PB := { V with entry := e }

/-- **The installed receipt verifier with the entry computed at the oracle.** -/
def verifyReceiptH (H : HIn → Dig) (V : PublicInstance PB) (eH : (HIn → Dig) → Entry (Layout PB))
    (frames : List (List UInt8)) : Option Unit :=
  verifyReceipt H (withEntry V (eH H)) frames

/-- **The deployed `st.transcript()`**: `base` with the transcript computed at `H` from the statement `s`. -/
def entryAt {Hdr : Type} (base : Entry (Layout PB)) (domain : List UInt8) (key : Option Dig) (hw : Hdr → ClsHdrW)
    (s : ClsStmt Hdr) (H : HIn → Dig) : Entry (Layout PB) :=
  { base with transcript := some (clsStart domain key hw H s) }

/-- **At a fixed oracle**, a public instance whose entry IS the entry computed there verifies as `verifyReceiptH`. -/
theorem verifyReceiptH_entryAt {Hdr : Type} (H : HIn → Dig) (V : PublicInstance PB) (base : Entry (Layout PB))
    (domain : List UInt8) (key : Option Dig) (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr)
    (he : V.entry = entryAt base domain key hw s H) (frames : List (List UInt8)) :
    verifyReceipt H V frames = verifyReceiptH H V (entryAt base domain key hw s) frames := by
  have hV : withEntry V (entryAt base domain key hw s H) = V := by
    rw [← he]
    rfl
  unfold verifyReceiptH
  rw [hV]

end Def

section Adapt

variable {PB : Type} {Vi : IncV} {p : RtPart} {L : ℕ}

/-- **The retyped entry at the oracle.** -/
def iEH (eH : (HIn → Dig) → Entry (Layout PB)) : (QB L → Dig) → Entry (SigJ PB Vi p) :=
  fun G => adaptE (eH (liftH G))

/-- **The entry's transcript at the oracle IS the deployed `st.transcript()`.** -/
theorem iEH_transcript {Hdr : Type} (base : Entry (Layout PB)) (domain : List UInt8) (key : Option Dig)
    (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr) (G : QB L → Dig) :
    (iEH (Vi := Vi) (p := p) (entryAt base domain key hw s) G).transcript
      = some (clsStart domain key hw (liftH G) s) := rfl

theorem iR_withEntry (V : PublicInstance PB) (e : Entry (Layout PB))
    (Ic : RtInc L (fun _ : Unit => Vi) (fun _ => gIn V) p) :
    iR (withEntry V e) Ic = iR V Ic := rfl

theorem iB_withEntry (V : PublicInstance PB) (e : Entry (Layout PB)) :
    iB (L := L) (Vi := Vi) (p := p) (withEntry V e) = iB V := rfl

theorem iI_withEntry (V : PublicInstance PB) (e : Entry (Layout PB)) :
    iI (L := L) (Vi := Vi) (p := p) (withEntry V e) = iI V := rfl

theorem iBT_withEntry (V : PublicInstance PB) (e : Entry (Layout PB)) :
    iBT (L := L) (Vi := Vi) (p := p) (withEntry V e) = iBT V := rfl

theorem iJT_withEntry (V : PublicInstance PB) (e : Entry (Layout PB)) :
    iJT (L := L) (Vi := Vi) (p := p) (withEntry V e) = iJT V := rfl

/-- **An accepted `verifyReceiptH` is J's `RunAcc`** at the entry computed at the oracle and the installed records. -/
theorem verifyReceiptH_adapt (V : PublicInstance PB) (eH : (HIn → Dig) → Entry (Layout PB))
    (Ic : RtInc L (fun _ : Unit => Vi) (fun _ => gIn V) p) (frames : (QB L → Dig) → List (List UInt8))
    (G : QB L → Dig) (h : verifyReceiptH (liftH G) V eH (frames G) = some ()) :
    RunAcc (iEH eH) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks frames G :=
  verifyReceipt_adapt (liftH G) (withEntry V (eH (liftH G))) Ic (frames G) h

end Adapt

/-! ## 2. J's run schedule at the installed record -/

section Sched

variable {PB : Type} {p : RtPart} {L : ℕ}

/-- An accepted IN-C step of the installed stage record is an accepted `jIncVerify` at `V.input`, `V.tokenRoot`. -/
theorem stagePub_inC {H : HIn → Dig} {V : PublicInstance PB} {seg : StageSeg} {t t' : Tr}
    {recs : List (Lane × TermClaim)} {pend : List Block.ZClaim} {br : Option Dig}
    (h : (stageStepsPub H V).inC seg t = some (t', recs, pend, br)) :
    jIncVerify H V.input V.tokenRoot seg t = .ok ((recs, pend), t') := by
  simp only [stageStepsPub, stageSteps] at h
  cases hv : jIncVerify H V.input V.tokenRoot seg t with
  | error e => rw [hv] at h; cases h
  | ok r =>
    rw [hv] at h
    obtain ⟨⟨ios, oc⟩, t''⟩ := r
    simp only [Except.toOption, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, -⟩ := h
    rfl

/-- **J's run schedule at the installed record with the entry computed at the oracle** (twin of `jRtInst`, at
`Vi := V.input`): `hstart` holds at every oracle with no premise. -/
def jRtI {Hdr : Type} (key : Option Dig) (domain : List UInt8) (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr)
    (hhf : 64 + ((hw s.hdr).shape.length + (hw s.hdr).params.length + (hw s.hdr).chunk.length + 84) ≤ L)
    (hL20 : 2 ^ 20 ≤ L) (V : PublicInstance PB) (Ic : RtInc L (fun _ : Unit => V.input) (fun _ => gIn V) p)
    (cx0 : IncCtx) (base : Entry (Layout PB)) :
    JRt key domain L (iEH (entryAt base domain key hw s)) (iR V Ic) (iI V) where
  hdr := clsHdrOf hw s
  hstart G tr0 h := jHdr_start domain key hw s (liftH G) tr0 h
  hhdrFit := jHdr_fit hw s L hhf
  stmtD _ := V.stmtDigest
  hbind G b root t := jBindRootC_ops (liftH G) V.stmtDigest b root t
  inOps seg := ZK60.Exec.Link.stpsOps (ZK60.ProtocolClassify.rtPartStps (jIncPart p) (jIncData V.input cx0 seg.1))
  inLen := (jIncPart p).len
  hin G seg t t' recs pend br h := by
    have hv := stagePub_inC (H := liftH G) (V := V) h
    obtain ⟨e, hok⟩ := jInc_ops (liftH G) V.input L hL20 p (gIn V) Ic cx0 V.tokenRoot seg.1 t recs pend t' seg.2 hv
    obtain ⟨h1, -, hA, hH, hX, hfit⟩ := hok
    exact ⟨e, ZK60.ProtocolClassify.rtPartStps_length _ _ h1 hA hH hX, hfit⟩
  bdig _ := V.blockDigest
  hstage G k t := jStageAbsC_ops (liftH G) V.blockDigest k t

end Sched

/-! ## Non-vacuity -/

section NonVac

/-- Trivial header words. -/
def fxW : ClsHdrW := ⟨[], zeroDig, zeroDig, [], zeroDig, zeroDig, []⟩

/-- A statement with the trivial header words. -/
def fxStmtW : ClsStmt ClsHdrW := ⟨fxW, zeroDig, 0⟩

/-- A second digest. -/
def fxD1 : Dig := ⟨List.replicate 32 1, by simp⟩

theorem fxD1_ne : fxD1 ≠ zeroDig := by
  intro h
  have := congrArg (fun d : Dig => d.toList.head?) h
  simp [fxD1, zeroDig] at this

/-- At a constant oracle the deployed start's state is that constant (the last absorb's answer). -/
theorem fxStart_state (d : Dig) : (clsStart [] none id (fun _ => d) fxStmtW).state = d := rfl

/-- **The deployed start depends on the oracle**: two constant oracles give two different starts. -/
theorem fxStart_ne :
    clsStart [] none id (fun _ => fxD1) fxStmtW ≠ clsStart [] none id (fun _ => zeroDig) fxStmtW := by
  intro h
  have := congrArg Tr.state h
  rw [fxStart_state, fxStart_state] at this
  exact fxD1_ne this

/-- **Failure fixture (FINDING 10, evaluated)**: no constant transcript equals the deployed start at every oracle. -/
theorem fxConst_fail (t : Tr) : ¬ ∀ d : Dig, t = clsStart [] none id (fun _ => d) fxStmtW :=
  fun h => fxStart_ne ((h fxD1).symm.trans (h zeroDig))

/-- **Witness**: the entry computed at the oracle has the deployed start as its transcript, at every oracle. -/
theorem fxAt_some (base : Entry (Layout Unit)) (H : HIn → Dig) :
    (entryAt base [] none id fxStmtW H).transcript = some (clsStart [] none id H fxStmtW) := rfl

/-- The component's non-vacuity (gate convention): at every oracle the entry computed there carries the deployed start
(any base entry); no constant transcript meets the deployed start at every oracle; the two digests differ. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := HIn → Dig
  premises _ := True
  honestAccepts H := (∀ base : Entry (Layout Unit),
      (entryAt base [] none id fxStmtW H).transcript = some (clsStart [] none id H fxStmtW))
    ∧ (∀ t : Tr, ¬ ∀ d : Dig, t = clsStart [] none id (fun _ => d) fxStmtW) ∧ fxD1 ≠ zeroDig

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fun _ => zeroDig, trivial, fun base => fxAt_some base _, fxConst_fail, fxD1_ne⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH
