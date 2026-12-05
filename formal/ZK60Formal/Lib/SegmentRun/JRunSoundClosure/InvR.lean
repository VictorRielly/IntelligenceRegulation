/-
D102 step 7, lane J7 closure, item 3, first piece: **the run-chain invariant of the single pass** and `PosJ.hposN_J`'s
invariant premises at the run root, reduced to ONE listing premise per segment.

* `AtP … c hds k P t pre`: the transcript `t` (key `k`, counter `opsCtr 0 pre`) sits after the items of the operations
  `pre` on the listed chain `(c, hds)` of J's forest, the chain's queries up to there already in the log `P`;
  `atP_mono` (monotone in the log);
* **`trp_opsP`**: replaying `ops` from such a transcript meets `Trp 0` (no counted position) with the invariant after
  `pre ++ ops`, given that the items of `pre ++ ops` are a prefix of the chain's listed items (`VPos.jOpsOC_posOK`);
* **`trp_newP`**: the fresh transcript is `AtP … []` at a chain whose start query is the run's start
  (`VPos.jcNewOC_posOK`); `trp_imp`;
* **`hposN_JR`**: `PosJ.hposN_J` with `InvN := AtP … []`, `InvS := AtP … hdr`, `InvJ j P y := AtP … y.1 y.2`:
  `hNew`, `hHdr`, `hIn`, the monotonicity and skip premises DISCHARGED (IN-C's cap by `VInJ.jcIn_full`); left: the
  run root's membership and start query (`hc`, `hcst`), the listing premises `hlH` (header) and `hlIn` (IN-C on the
  path), and `hB` (each block computation keeps the invariant on `VSingG.PathF`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `fxAtP_ok` (at `VPos`'s fixture forest the fresh transcript meets the
invariant at the empty prefix and one squeeze keeps it: the listing premise is satisfiable); failure fixture `fxAtP_fail` (the invariant at a
transcript whose counter is `1` fails at the empty prefix: the counter clause is load-bearing).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.PosJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.InvR

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.B6b.TowerExec (BlockSrc Role BlockCfg NIt)
open ZK60.ProtocolClassify (RtPart RtInc)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.HonestShield (KeySep)
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance)
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VPos (PosOK jOpsOC_posOK jcNewOC_posOK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecOC (decFrameOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (gIn)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base (FirstOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (PosN Trp)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingG (PathF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ (inOpsJ decInJ blkOCJ vOCJ jcIn_full)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosJ (hposN_J)

section Inv

variable {R : List UInt8 → Bool} {Ks : Option Dig → Prop} [DecidablePred Ks] {L : ℕ} {ι : Type}

/-- **The run-chain invariant**: `t` (key `k`, counter `opsCtr 0 pre`) sits after the items of `pre` on the listed
chain `(c, hds)` of J's forest; the chain's queries up to there are in the log `P`. -/
def AtP (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
    (S : Steps (ItF R Ks L)) (H : QB L → Dig) (rep : List (ι × List (ItF R Ks L))) (c : ι) (hds : List (ItF R Ks L))
    (k : Option Dig) (P : List (QB L × Dig)) (t : Tr) (pre : List Op) : Prop :=
  (c, hds) ∈ rep ∧ t.key = k ∧ t.counter = opsCtr 0 pre
    ∧ t.state = ((forestJ R Ks L st hinj hst).toEnc c).lastD H
      (((forestJ R Ks L st hinj hst).toEnc c).chainFrom H [] ((hds.flatMap S.items).take pre.length))
    ∧ ∀ z ∈ OC.queries H (((forestJ R Ks L st hinj hst).toEnc c).chainOC ((hds.flatMap S.items).take pre.length)),
      z ∈ P.map Prod.fst

variable {st : ι → QB L} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}

/-- The invariant is monotone in the log. -/
theorem atP_mono (S : Steps (ItF R Ks L)) (H : QB L → Dig) (rep : List (ι × List (ItF R Ks L))) (c : ι)
    (hds : List (ItF R Ks L)) (k : Option Dig) (P P' : List (QB L × Dig)) (t : Tr) (pre : List Op)
    (h : AtP st hinj hst S H rep c hds k P t pre) : AtP st hinj hst S H rep c hds k (P ++ P') t pre := by
  obtain ⟨hc, hk, hctr, hs, hq⟩ := h
  refine ⟨hc, hk, hctr, hs, fun z hz => ?_⟩
  rw [List.map_append]
  exact List.mem_append_left _ (hq z hz)

/-- `Trp` is monotone in its post-condition. -/
theorem trp_imp {α : Type} (S : Steps (ItF R Ks L)) (H : QB L → Dig) (rep : List (ι × List (ItF R Ks L))) (n : ℕ)
    {Q Q' : List (QB L × Dig) → α → Prop} (hQ : ∀ P a, Q P a → Q' P a) {P : List (QB L × Dig)}
    {x : OC (QB L) Dig α} (h : Trp (forestJ R Ks L st hinj hst) S H rep n Q P x) :
    Trp (forestJ R Ks L st hinj hst) S H rep n Q' P x :=
  ⟨h.1, hQ _ _ h.2⟩

/-- **Replaying operations keeps the invariant** (no counted position), given that the items of `pre ++ ops` are a
prefix of the chain's listed items. -/
theorem trp_opsP (S : Steps (ItF R Ks L)) (H : QB L → Dig) (rep : List (ι × List (ItF R Ks L))) (c : ι)
    (hds : List (ItF R Ks L)) (k : Option Dig) (P : List (QB L × Dig)) (t : Tr) (pre ops : List Op)
    (h : AtP st hinj hst S H rep c hds k P t pre)
    (hl : (opItems 0 (pre ++ ops)).map (NIt.std k) <+: (hds.flatMap S.items).map (fun x => x.1.1)) :
    Trp (forestJ R Ks L st hinj hst) S H rep 0 (fun P' t' => AtP st hinj hst S H rep c hds k P' t' (pre ++ ops)) P
      (jOpsOC t ops) := by
  obtain ⟨hc, hk, hctr, hs, hq⟩ := h
  have hpfx : (opItems t.counter ops).map (NIt.std k)
      <+: ((hds.flatMap S.items).drop pre.length).map (fun x => x.1.1) := by
    rw [hctr, List.map_drop]
    rw [opItems_append, List.map_append] at hl
    obtain ⟨r, hr⟩ := hl
    refine ⟨r, ?_⟩
    rw [← hr, List.append_assoc, List.drop_left' (by rw [List.length_map, opItems_length])]
  have hJ := jOpsOC_posOK S H rep c hds hc k ops t pre.length P hk hs hpfx hq
  refine ⟨⟨∅, by simp, hJ.1⟩, hc, hJ.2.1, ?_, ?_, ?_⟩
  · rw [jOpsOC_run, runOps_counter, hctr, opsCtr_append]
  · rw [List.length_append]
    exact hJ.2.2.1
  · rw [List.length_append]
    exact hJ.2.2.2

/-- **The fresh transcript meets the invariant at the empty prefix** of a listed chain whose start query is the
run's start. -/
theorem trp_newP (S : Steps (ItF R Ks L)) (H : QB L → Dig) (rep : List (ι × List (ItF R Ks L))) (c : ι)
    (hds : List (ItF R Ks L)) (hc : (c, hds) ∈ rep) (domain : List UInt8) (key : Option Dig)
    (hL : (startMsg domain).length ≤ L) (hcst : st c = (key, ⟨startMsg domain, hL⟩)) (P : List (QB L × Dig)) :
    Trp (forestJ R Ks L st hinj hst) S H rep 0 (fun P' t => AtP st hinj hst S H rep c hds key P' t []) P
      (jcNewOC domain key) := by
  have h := jcNewOC_posOK (st := st) (hinj := hinj) (hst := hst) S H rep c hds domain key hL hcst P
  exact ⟨⟨∅, by simp, h.1⟩, hc, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

end Inv

/-! ## `hposN_J`'s invariant premises at the run root -/

section Pos

variable {R : List UInt8 → Bool} {Ks : Option Dig → Prop} [DecidablePred Ks] {L : ℕ} {ι : Type}
  {st : ι → QB L} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}
variable {PB FPj : Type}

/-- **`hposN` AT J'S FOREST WITH THE RUN-ROOT INVARIANT**: `PosJ.hposN_J` at `InvN := AtP … []`, `InvS := AtP … hdr`,
`InvJ j P y := AtP … y.1 y.2` (the run root `(cR, hdsR)` of the listing, key `key`); `hNew`, `hHdr`, `hIn` and the
monotonicity / skip premises are discharged. Left: the run root's listing (`hc`, `hcst`, `hlH`, `hlIn`) and `hB`. -/
theorem hposN_JR (S : Steps (ItF R Ks L)) (H : QB L → Dig) (rep : List (ι × List (ItF R Ks L)))
    (domain : List UInt8) (key : Option Dig) (hdr : List Op) (Vi : IncV) (p : RtPart) (cx0 : IncCtx)
    (V : PublicInstance PB) (J : ℕ → JParams BlockSrc FPj) (nB : ℕ → ℕ) (d0 : BlockSrc × List Fp2 × List Fp2)
    (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOC L BlockSrc FPj) (o0 : JOut) (segs : List (List UInt8))
    (hsep : ∀ k, Ks k → KeySep V.maskTag k)
    (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (Ic : RtInc Lq (fun _ : Unit => Vi) (fun _ => gIn V) p)
    (cR : ι) (hdsR : List (ItF R Ks L)) (hc : (cR, hdsR) ∈ rep) (hL : (startMsg domain).length ≤ L)
    (hcst : st cR = (key, ⟨startMsg domain, hL⟩))
    (hlH : (opItems 0 hdr).map (NIt.std key) <+: (hdsR.flatMap S.items).map (fun x => x.1.1))
    (hlIn : ∀ P t0 raw0 p0 (d : JInSeg Vi p × Dig × Dig), segs[0]? = some raw0 → (posOC t0).run H = p0 →
      (decInJ Vi p V raw0 (Tr.state t0) p0).run H = some d → AtP st hinj hst S H rep cR hdsR key P t0 hdr →
      (opItems 0 (hdr ++ (jBindOps (V.stmtDigest (Tr.state t0)) d.2.1 ++ inOpsJ Vi p cx0 d.1))).map (NIt.std key)
        <+: (hdsR.flatMap S.items).map (fun x => x.1.1))
    (P0 : List (QB L × Dig))
    (hB : ∀ P b j raw q fr fin (y : Tr × List Op), j < blocks →
      PathF (fun j r b q => decFrameOC V j r b q) posOC b segs H j raw q fr fin y.1 →
      AtP st hinj hst S H rep cR hdsR key P y.1 y.2 →
      Trp (forestJ R Ks L st hinj hst) S H rep 0
        (fun P' z => AtP st hinj hst S H rep cR hdsR key P' z.2 (y.2 ++ z.1)) P
        (blkOCJ J V.blockDigest nB d0 tags cfg F j fr y.1)) :
    PosN (forestJ R Ks L st hinj hst) S H rep 56 P0
      ((vOCJ domain key hdr Vi p cx0 V (blkOCJ J V.blockDigest nB d0 tags cfg F) o0 segs).runLog H).2 :=
  hposN_J S H rep domain key hdr Vi p cx0 V J nB d0 tags cfg F o0 segs hsep
    (fun P t => AtP st hinj hst S H rep cR hdsR key P t [])
    (fun P t => AtP st hinj hst S H rep cR hdsR key P t hdr)
    (fun _ P y => AtP st hinj hst S H rep cR hdsR key P y.1 y.2)
    (fun P P' t h => atP_mono S H rep cR hdsR key P P' t hdr h)
    (fun _ P P' y h => atP_mono S H rep cR hdsR key P P' y.1 y.2 h)
    (fun _ _ _ _ h => h) P0
    (trp_newP S H rep cR hdsR hc domain key hL hcst P0)
    (fun P tn h => trp_opsP S H rep cR hdsR key P tn [] hdr h (by rw [List.nil_append]; exact hlH))
    (fun P t0 raw0 p0 d hr hp hd h => by
      rw [jcIn_full Lq hL20 Vi p (gIn V) Ic cx0 d.1 t0 (V.stmtDigest (Tr.state t0)) d.2.1]
      refine trp_imp S H rep 0 (fun P' t1 h1 => ?_)
        (trp_opsP S H rep cR hdsR key P t0 hdr _ h (hlIn P t0 raw0 p0 d hr hp hd h))
      rw [← List.append_assoc] at h1
      exact h1)
    hB

end Pos

/-! ## Non-vacuity -/

section NonVac

/-- **Failure fixture**: a transcript whose counter is `1` does not meet the invariant at the empty prefix (the
counter clause is load-bearing). -/
theorem fxAtP_fail {R : List UInt8 → Bool} {Ks : Option Dig → Prop} [DecidablePred Ks] {L : ℕ} {ι : Type}
    (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
    (S : Steps (ItF R Ks L)) (H : QB L → Dig) (rep : List (ι × List (ItF R Ks L))) (c : ι)
    (hds : List (ItF R Ks L)) (k : Option Dig) (P : List (QB L × Dig)) (d : Dig) :
    ¬ AtP st hinj hst S H rep c hds k P ⟨d, 1, k⟩ [] := by
  rintro ⟨-, -, hctr, -, -⟩
  exact absurd hctr (show (1 : UInt64) ≠ 0 by decide)

open ZK60.Lib (oneSteps flatMap_oneSteps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VPos (fxItV)

/-- The fixture forest's start: one root at the empty domain's start query, key `none`. -/
def fxStR : Unit → QB 64 := fun _ => (none, ⟨startMsg [], by decide⟩)

/-- **Witness**: at `VPos`'s fixture forest, the fresh transcript meets the invariant at the empty prefix, and one
squeeze from it meets the invariant after `[squeeze]` (the listing premise of `trp_opsP` holds there). -/
theorem fxAtP_ok (H : QB 64 → Dig) :
    Trp (forestJ (fun _ => false) (· = none) 64 fxStR (fun _ _ _ => rfl) (fun _ => rfl)) (oneSteps _) H
      [((), [fxItV])] 0
      (fun P' t' => AtP fxStR (fun _ _ _ => rfl) (fun _ => rfl) (oneSteps _) H [((), [fxItV])] () [fxItV] none P' t'
        ([] ++ [Op.squeeze]))
      ((jcNewOC (L := 64) [] none).runLog H).2 (jOpsOC ((jcNewOC (L := 64) [] none).run H) [Op.squeeze]) := by
  have h := trp_newP (R := fun _ => false) (Ks := (· = none)) (L := 64) (st := fxStR) (hinj := fun _ _ _ => rfl)
    (hst := fun _ => rfl) (oneSteps _) H [((), [fxItV])] () [fxItV] List.mem_cons_self [] none (by decide) rfl []
  have h2 := h.2
  simp only [List.nil_append] at h2
  refine trp_opsP (oneSteps _) H [((), [fxItV])] () [fxItV] none _ _ [] [Op.squeeze] h2 ?_
  rw [flatMap_oneSteps]
  exact List.prefix_refl _

/-- The component's non-vacuity (gate convention): the invariant and the listing premise are met at the fixture forest
(`fxAtP_ok`), and the counter clause is load-bearing (`fxAtP_fail`). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := QB 64 → Dig
  premises _ := True
  honestAccepts H :=
    Trp (forestJ (fun _ => false) (· = none) 64 fxStR (fun _ _ _ => rfl) (fun _ => rfl)) (oneSteps _) H
      [((), [fxItV])] 0
      (fun P' t' => AtP fxStR (fun _ _ _ => rfl) (fun _ => rfl) (oneSteps _) H [((), [fxItV])] () [fxItV] none P' t'
        ([] ++ [Op.squeeze]))
      ((jcNewOC (L := 64) [] none).runLog H).2 (jOpsOC ((jcNewOC (L := 64) [] none).run H) [Op.squeeze])
    ∧ ¬ AtP fxStR (fun _ _ _ => rfl) (fun _ => rfl) (oneSteps _) H [((), [fxItV])] () [fxItV] none [] ⟨zeroDig, 1, none⟩
      []

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fun _ => zeroDig, trivial, fxAtP_ok _, fxAtP_fail fxStR _ _ _ _ _ _ _ _ _ zeroDig⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.InvR
