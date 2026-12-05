/-
D102 step 7, lane J7 closure, item 2 (the parts that do not wait on the header parse): **`FinJ.jrun_J`'s `hposN` at
J's forest reduced to the invariant premises**.

`VSingG.vSingOCG_trp` gives `PosN (2·(nb + 2))` of the single pass's log from component facts. At J's forest
(`ForestJ.forestJ R Ks L st hinj hst`) and the installed components (`VInJ.vOCJ` with `VInJ.blkOCJ`), four of them are
discharged here, at every oracle, prefix and replay listing, under key separation of the mask tag from every key of
`Ks` (`hsep`, a public fact about J's keys):

* the position tag `hP`: `PosN 2` (`VPos.posOC_posOK`, `range 2`);
* the IN-C decoder `hI` (`KeysQ.jDecInOC_keysQ` with `groupReadOC_keysQ`), the frame decoder `hF`
  (`KeysQ.decFrameOC_keysQ`), the OUT-C decoder `hO` (`KeysQ.decOutOC_keysQ`): `PosN 0`, their queries all under the
  mask tag's keys, none in `Ks` (`KeysQ.allQ_notKs_tag`, `KeysQ.posOK_allQ`).

**`hposN_J`**: `PosN 56` of `vOCJ`'s log at J's forest from the invariant premises only: `InvN`, `InvS`, `InvJ` with
their monotonicity and skip facts, `hNew` (the fresh run transcript), `hHdr` (the header), `hIn` (IN-C on its path)
and `hB` (each block on its guarded path `VSingG.PathF`; `VPathJ.pathF_full` makes the block computation the uncapped
one there). These read the run chain's listing in `rep` (the header parse under `CBRun.wRun`), so they are the next
pieces; nothing here carries a conclusion.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `VPos`'s fixture forest a link query's one-entry log meets `PosN 1`
(`fxPosN_one`); failure fixture `fxPosN_zero`: it does not meet `PosN 0`, so the counted positions are load-bearing.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.VSingG
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.VInJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.KeysQ

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.PosJ

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.ProtocolClassify (RtPart)
open ZK60.B6b.TowerExec (BlockSrc Role BlockCfg)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.HonestShield (KeySep)
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance)
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VPos (PosOK posOC_posOK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KeysQ (allQ_notKs_tag posOK_allQ jDecInOC_keysQ groupReadOC_keysQ
  decFrameOC_keysQ decOutOC_keysQ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecIO (decOutOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecOC (decFrameOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (gIn)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base (FirstOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (PosN Trp)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingG (PathF vSingOCG_trp)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ (inOpsJ decInJ blkOCJ vOCJ)

section Pos

variable {R : List UInt8 → Bool} {Ks : Option Dig → Prop} [DecidablePred Ks] {L : ℕ} {ι : Type}
  {st : ι → QB L} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}
variable {PB FPj : Type}

/-- **`hposN` AT J'S FOREST FROM THE INVARIANT PREMISES**: the single pass at the installed components has at most `56`
counted positions; the position tag and the three decoders are discharged under key separation. -/
theorem hposN_J (S : Steps (ItF R Ks L)) (H : QB L → Dig) (rep : List (ι × List (ItF R Ks L)))
    (domain : List UInt8) (key : Option Dig) (hdr : List Op) (Vi : IncV) (p : RtPart) (cx0 : IncCtx)
    (V : PublicInstance PB) (J : ℕ → JParams BlockSrc FPj) (nB : ℕ → ℕ) (d0 : BlockSrc × List Fp2 × List Fp2)
    (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOC L BlockSrc FPj) (o0 : JOut) (segs : List (List UInt8))
    (hsep : ∀ k, Ks k → KeySep V.maskTag k)
    (InvN InvS : List (QB L × Dig) → Tr → Prop) (InvJ : ℕ → List (QB L × Dig) → Tr × List Op → Prop)
    (hInvSM : ∀ P P' t, InvS P t → InvS (P ++ P') t) (hInvM : ∀ j P P' y, InvJ j P y → InvJ j (P ++ P') y)
    (hSkip : ∀ j P y, j < blocks → InvJ j P y → InvJ (j + 1) P y)
    (P0 : List (QB L × Dig))
    (hNew : Trp (forestJ R Ks L st hinj hst) S H rep 0 InvN P0 (jcNewOC domain key))
    (hHdr : ∀ P tn, InvN P tn → Trp (forestJ R Ks L st hinj hst) S H rep 0 InvS P (jOpsOC tn hdr))
    (hIn : ∀ P t0 raw0 p0 (d : JInSeg Vi p × Dig × Dig), segs[0]? = some raw0 → (posOC t0).run H = p0 →
      (decInJ Vi p V raw0 (Tr.state t0) p0).run H = some d → InvS P t0 →
      Trp (forestJ R Ks L st hinj hst) S H rep 0
        (fun P' t1 => InvJ 0 P' (t1, hdr ++ jBindOps (V.stmtDigest (Tr.state t0)) d.2.1 ++ inOpsJ Vi p cx0 d.1)) P
        (jcOpsN (2 + (jIncPart p).len) t0 (jBindOps (V.stmtDigest (Tr.state t0)) d.2.1 ++ inOpsJ Vi p cx0 d.1)))
    (hB : ∀ P b j raw q fr fin y, j < blocks →
      PathF (fun j r b q => decFrameOC V j r b q) posOC b segs H j raw q fr fin y.1 → InvJ j P y →
      Trp (forestJ R Ks L st hinj hst) S H rep 0 (fun P' z => InvJ (j + 1) P' (z.2, y.2 ++ z.1)) P
        (blkOCJ J V.blockDigest nB d0 tags cfg F j fr y.1)) :
    PosN (forestJ R Ks L st hinj hst) S H rep 56 P0
      ((vOCJ domain key hdr Vi p cx0 V (blkOCJ J V.blockDigest nB d0 tags cfg F) o0 segs).runLog H).2 :=
  vSingOCG_trp (forestJ R Ks L st hinj hst) S H rep domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest
    V.blockDigest Tr.state posOC (decInJ Vi p V) (fun j r b q => decFrameOC V j r b q)
    (blkOCJ J V.blockDigest nB d0 tags cfg F) o0 blocks (decOutOC V) segs InvN InvS InvJ hInvSM hInvM hSkip P0 hNew
    hHdr hIn
    (fun P t => ⟨Finset.range 2, by simp, posOC_posOK _ S H rep P t⟩)
    (fun P raw b q => ⟨∅, by simp, posOK_allQ S H rep P (allQ_notKs_tag hsep
      (jDecInOC_keysQ _ _ _ _ _ _ _ _ (fun i k r => groupReadOC_keysQ V.maskTag (gIn V) i k r) _ raw b q))⟩)
    (fun P j raw b q => ⟨∅, by simp, posOK_allQ S H rep P (allQ_notKs_tag hsep (decFrameOC_keysQ V j raw b q))⟩)
    hB
    (fun P raw b q => ⟨∅, by simp, posOK_allQ S H rep P (allQ_notKs_tag hsep (decOutOC_keysQ V raw b q))⟩)

end Pos

/-! ## Non-vacuity -/

section NonVac

open ZK60.Lib (oneSteps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (fxForest fxQ)

/-- **Witness**: a link query's one-entry log meets `PosN 1` at `VPos`'s fixture forest (one counted position). -/
theorem fxPosN_one (H : QB 64 → Dig) : PosN fxForest (oneSteps _) H [] 1 [] [(fxQ none, H (fxQ none))] :=
  ⟨Finset.range 1, by simp, VPos.fxV_counted H⟩

/-- **Failure fixture**: it does NOT meet `PosN 0` (the query is a link of the forest, `VPos.fxV_fail`): the counted
positions `hposN_J` allows (the position tags' squeezes) are needed. -/
theorem fxPosN_zero (H : QB 64 → Dig) : ¬ PosN fxForest (oneSteps _) H [] 0 [] [(fxQ none, H (fxQ none))] := by
  rintro ⟨X, hX, hp⟩
  have h0 : X = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hX)
  subst h0
  exact VPos.fxV_fail H hp

/-- The component's non-vacuity (gate convention): one counted position suffices for a link query's log and none does
not. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := QB 64 → Dig
  premises _ := True
  honestAccepts H := PosN fxForest (oneSteps _) H [] 1 [] [(fxQ none, H (fxQ none))]
    ∧ ¬ PosN fxForest (oneSteps _) H [] 0 [] [(fxQ none, H (fxQ none))]

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fun _ => zeroDig, trivial, fxPosN_one _, fxPosN_zero _⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.PosJ
