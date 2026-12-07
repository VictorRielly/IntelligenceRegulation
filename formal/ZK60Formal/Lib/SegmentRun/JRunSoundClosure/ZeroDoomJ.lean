/-
Profile J (`w16b6j-dev-v1`), the extraction term's zero-padding event (finding 14, the J-native route), step 1:
**a non-zero decoded input word past the tokens dooms stage IN-C on J's run.**

W16R2's `ssh_hdzW_gen` reads the stage IO semantics in the matrix form `stgCsIOm`; J's IN-C reads `Stages`' semantics
`jCsIOI U jcsEv xJ pos epX` (the endpoint functional `epX` on `.inp`, J's plane `0` on `.out`). The zero-padding
argument reads `.inp` only (the define polynomial of slot `0` at a word's bits is the endpoint claim there), so it ports
with `hIO0` from `Stages.InC.jcsi_ioDeg`:

* **`jz_hdzW_gen`**: `ssh_hdzW_gen` at `jCsIOI` for any endpoint functional `epX = claimSem … (XI v)` non-zero at the
  word's entry on every header showing the input root `r`;
* **`jz_hdzW_ops`**: at `XI := epUxV` and a commitment `C` given as `epTokenCommit …` (W16R2's `shdU1_hdzW_epxOps` at
  J's semantics): a non-zero decoded word `(C.decodeIn (epxOps … lg s) 768).1 (C.place k) i` with
  `tokens ≤ k·2^8 + i < inEpWords` dooms the stage;
* **`jz_hroot`**: the header of J's run shows the statement's input root at position `1` under `abRdIn`;
* **`jz_doom_run`**: at J's installed endpoint (`epX := RunEp.endpointClaim`, the input commitment `shdP_cin`), on a trace
  of J's accepted run: IN-C's reading at the run's transcript exists, and a decoded data-row word that is not a token
  position (`¬ ∃ t, shdP_epPos t = (k, i)`, the negation of `JEpLinkU.jZero`'s clause) and non-zero dooms IN-C there.
  The conclusion has exactly the form of `RunEp.jcsr_inc_doom_run_cl`'s, so the stage covers' remaining case split
  applies unchanged.

Named premises: J's stage instance facts (those of `jcsr_inc_doom_run_cl` that the doom reads), the header identity
`hhdr`, the trace and its canonical core, the word `(k, i)` and its two facts. No `CloseIn`: the doom holds at every log.
None carries a conclusion.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the word premise is satisfiable and load-bearing: the word `(0, 128)` is
not a token position (`jz_word_off`), and the word `(0, 0)` is (`jz_word_on`). No probability bound here.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.RunEp
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.InC
import ZK60Formal.RunStgShieldIOPin
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.ZeroDoomJ

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.TokenRun ZK60.Assembly ZK60.StageX
open ZK60.ProtocolClassify ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.Circuit (GF gP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.J.Run (jCsIOI)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsEv)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.InC (jcsi_ioDeg)
open Code

/-! ## 1. The doom at J's IO semantics -/

section Gen

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  (tag : MTag) {L : ℕ} (h64 : 64 ≤ L)

/-- **`hdzW` AT J'S IN-C IO SEMANTICS** (`ssh_hdzW_gen` at `jCsIOI U jcsEv xJ pos epX`): an endpoint functional
`epX = claimSem … (XI v)` whose matrix is non-zero at the word `x0` past the tokens on every header showing the input
root dooms stage IN-C. -/
theorem jz_hdzW_gen (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (P0 : Block.BlockParams) (Vi : IncV) (Pof : List Fp2 → Block.BlockParams)
    (hPof : ∀ ch, Pof ch = Vi.bp (incCtx Vi.pub ch)) (n0 hdrLen m lc h Q e rA rH : ℕ)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (pos : ℕ) (epX : StgVw L → Block.ZClaim → K)
    (Rr : ℕ) (XI : StgVw L → Fin Rr → Fin (2 ^ 8 + 256) → K)
    (hepX : ∀ v z, epX v z = claimSem U Rr 8 256 (XI v) z)
    (hostOf : ℕ → List (ℕ × ℕ)) (F : StgVw L → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K)
    (dg : ℕ → ℕ) (eI : ℕ) (Λ : StgVw L → List (List UInt8 × K) → Prop)
    (G : QB L → Dig) (Lg : List (QB L × Dig)) (τ : List (TItem × Dig)) (r : Dig)
    (hP : ∀ ch, StgSame P0 (Pof ch))
    (hgeom : ∀ ch k, k < (Pof ch).geom.slots.length → 1 ≤ (Block.slotShape (Pof ch) k).2.2)
    (hgt : ∀ ch, (Pof ch).geom.slots.length = (Pof ch).geom.terms.length)
    (hslots : 0 < P0.geom.slots.length)
    (hlc : Vi.pub.lt ≤ lc) (hep : Vi.pub.epLogN = 8) (hpow : 2 ^ clog2 Vi.pub.inEpWords = Vi.pub.inEpWords)
    (hroot : ∀ a, 1 < a → (Block.absAt (τ.take a) 1).bind abRdIn = some r)
    (x0 : ℕ) (hT : Vi.pub.tokens ≤ x0) (hx0 : x0 < Vi.pub.inEpWords) (hR : x0 / 2 ^ 8 < Rr)
    (hXI : ∀ (hd : List (TItem × Dig)) (x : List UInt8), Block.absAt hd 1 = some x → abRdIn x = some r →
      XI (stgVw (Exec.Block.absOfC (chainEncB key domain hs L hL)) Lg hd) ⟨x0 / 2 ^ 8, hR⟩
        ⟨x0 % 2 ^ 8, by have := Nat.mod_lt x0 (Nat.two_pow_pos 8); omega⟩ ≠ 0) :
    StgDoomAtV U key domain P0 Pof m hdrLen (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) hostOf
      (Exec.Block.absOfC (chainEncB key domain hs L hL)) F
      (sshΦIC U hbij tag h64 P0 Vi n0 hdrLen m lc h Q e rA rH (jCsIOI U jcsEv xJ pos epX))
      dg eI Λ G Lg τ := by
  set lw := clog2 Vi.pub.inEpWords with hlw
  set csIO := jCsIOI U jcsEv xJ pos epX with hcsIO
  have hge : 2 ^ 8 ≤ Vi.pub.inEpWords := by
    show 2 ^ 8 ≤ max Vi.pub.tPad (2 ^ Vi.pub.epLogN)
    rw [hep]; exact le_max_right _ _
  have hlw8 : 8 ≤ lw := by
    have h2 : 2 ^ 8 ≤ 2 ^ lw := by rw [hlw, hpow]; exact hge
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h2
  have hx0w : x0 < 2 ^ lw := by rw [hlw, hpow]; exact hx0
  have hdraws : ∀ ch, P0.draws 0 = lw := fun ch => by rw [(hP ch).1, hPof ch]; rfl
  have hN : stgN P0 0 = lw + 1 := by
    unfold stgN; rw [stg_slotShape (hP []), hPof []]; rfl
  have h0 : 0 ∈ stgDrawing P0 := by
    unfold stgDrawing
    refine List.mem_filter.mpr ⟨List.mem_range.mpr hslots, ?_⟩
    rw [hdraws []]
    simp only [decide_eq_true_eq]
    omega
  have hIO0 : StgCsIODeg U hbij Vi.pub.epLogN (IncPrivIO0 Vi.pub) csIO :=
    jcsi_ioDeg U hbij hU xJ pos Vi.pub.epLogN epX Rr 8 256 XI hepX (IncPrivIO0 Vi.pub)
      (fun _ _ _ => le_trans (min_le_right _ _) (le_of_eq hep))
  refine ssh_doomAtV_of_def0 U key domain P0 Pof m hdrLen _ hostOf _ F _ dg eI Λ G Lg τ hP hgeom hgt h0 ?_
  intro hdr core ch rs hrd
  have hq : ∃ q, core.slots[0]? = some q := by
    have hl : core.slots.length = (Pof ch).geom.slots.length := hrd.2.2.2.1.1
    have : 0 < core.slots.length := by rw [hl, ← (hP ch).2]; exact hslots
    exact ⟨_, List.getElem?_eq_getElem this⟩
  obtain ⟨q, hq⟩ := hq
  obtain ⟨htk, -⟩ := stg_rd_def key domain Pof m hdrLen _ G τ hdr core ch rs hrd (hgt ch) 0 q hq
  have hpos : 1 < stgDefPos (Pof ch) m hdrLen 0 := by unfold stgDefPos; omega
  have hr1 := hroot _ hpos
  rw [htk, List.take_zero] at hr1
  obtain ⟨x, hx, hrx⟩ := Option.bind_eq_some_iff.mp hr1
  refine ⟨fun a => bit (mb lw x0 a), ?_⟩
  change stgΦBC U hbij P0 (Vi.bp (incCtx Vi.pub ch)) (incElog Vi.pub Vi.geo.bLogN)
      (stgCsv U tag h64 lc h Q e rA rH hdrLen (hdrLen + 4 + m) csIO
        (stgVw (Exec.Block.absOfC (chainEncB key domain hs L hL)) Lg (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
          (hdr ++ StageFS.stageRootOps (Pof ch) core m ++ Block.fullOps (Pof ch) 0 []))))
      (Fp2.zero, Fp2.zero, Fp2.zero) [] 0 (stgWords U hbij (fun a : Fin (P0.draws 0) => (bit (mb lw x0 a) : K))) ≠ 0
  have hP' : StgSame P0 (Vi.bp (incCtx Vi.pub ch)) := by rw [← hPof ch]; exact hP ch
  rw [ssh_inc0_Φ_bool U hbij tag h64 hU P0 Vi ch hP' lc h Q e rA rH hdrLen (hdrLen + 4 + m) csIO _ hlc hIO0 hpow x0 hT hx0]
  set xs : Fin (stgN P0 0) → K := fun i => (bit (decide (i.val < lw) && mb lw x0 i) : K) with hxs
  have hxr : ∀ a, a < lw → Block.xrK lw xs a = bit (mb lw x0 a) := by
    intro a ha
    unfold Block.xrK
    rw [ite_eq_left ha, xg_bitv _ a (by omega)]
    simp [ha]
  have hsel : Block.selK lw 1 xs = 1 := by
    unfold Block.selK Block.yeK
    rw [Finset.prod_range_one, Nat.add_zero, xg_bitv _ lw (by omega)]
    simp [bit]
  have hcm : Block.cmK lw 1 xs 0 = 0 := by
    unfold Block.cmK Block.yeK
    rw [Nat.add_zero, xg_bitv _ lw (by omega)]
    simp [bit]
  have hep' : (atLog (Vi.bp (incCtx Vi.pub ch)) (incElog Vi.pub Vi.geo.bLogN 0)).endpointLogN = 8 := by
    show incElog Vi.pub Vi.geo.bLogN 0 = 8
    unfold incElog; rw [ite_eq_left rfl, hep]
  show epX _ _ ≠ 0
  rw [hepX, ssh_endClaim_bool U hbij hU _ 8 hep' Rr 256 _ lw 1 hN xs lw Vi.geo.epDataRows x0 rfl hlw8 (by omega) hx0w hR
    hxr hsel hcm]
  exact hXI _ x hx hrx

/-- **`hdzW` AT THE RUN'S INPUT-ENDPOINT MATRIX, J'S SEMANTICS** (W16R2's `shdU1_hdzW_epxOps` at `jCsIOI`): a commitment
`C = epTokenCommit …`, its checked extraction `ops` (`HEq` to `epxOps`), an endpoint functional `epX = claimSem … (epUxV
… v)`; a non-zero decoded word at `(k, i)` with `tokens ≤ k·2^8 + i < inEpWords` dooms stage IN-C. -/
theorem jz_hdzW_ops {Hdr Salt : Type} [Fintype K] (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig)
    (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (P0 : Block.BlockParams) (Vi : IncV) (Pof : List Fp2 → Block.BlockParams)
    (hPof : ∀ ch, Pof ch = Vi.bp (incCtx Vi.pub ch)) (n0 hdrLen m lc h Q e rA rH : ℕ)
    {T : Type} (Rr dR : ℕ) {pos : T → Fin dR × Fin (2 ^ 8)}
    (hpos : Function.Injective pos) (place : Fin dR → Fin Rr) (hPlace : ∀ k : Fin dR, (place k).val = k.val)
    (msg : (T → ℕ) → Salt → Fin Rr → Fin (2 ^ 8) → GF)
    (msg_place : ∀ v r k, msg v r (place k) = posPlane pos v k) (pad : Salt → Fin Rr → Fin 256 → GF)
    (salt : Salt → Fin (2 ^ 11) → Dig) (path : Salt → Fin (2 ^ 11) → List Dig) (tagc : MTag)
    (C : PlaneCommit (T → ℕ) (ClsStmt Hdr) Salt)
    (hC : C = epTokenCommit Rr dR hpos place msg msg_place pad salt path (ClsStmt.inRoot (Hdr := Hdr)) tagc)
    (ops : List (QB L × Dig) → ClsStmt Hdr → Fin C.N → Option (MerkleOpening Dig Dig (ColR C.R)))
    (hops : ∀ lg s, HEq (ops lg s) (epxOps (Hdr := Hdr) tag L h64 key domain hs hL abRdIn 11 Rr (N := 2 ^ 11) lg s))
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (ipos : ℕ) (epX : StgVw L → Block.ZClaim → K)
    (hepX : ∀ v z, epX v z = claimSem U Rr 8 256 (epUxV tag L h64 key domain hs hL Rr v) z)
    (hostOf : ℕ → List (ℕ × ℕ)) (F : StgVw L → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K)
    (dg : ℕ → ℕ) (eI : ℕ) (Λ : StgVw L → List (List UInt8 × K) → Prop)
    (G : QB L → Dig) (Lg : List (QB L × Dig)) (τ : List (TItem × Dig)) (s : ClsStmt Hdr)
    (hP : ∀ ch, StgSame P0 (Pof ch))
    (hgeom : ∀ ch k, k < (Pof ch).geom.slots.length → 1 ≤ (Block.slotShape (Pof ch) k).2.2)
    (hgt : ∀ ch, (Pof ch).geom.slots.length = (Pof ch).geom.terms.length)
    (hslots : 0 < P0.geom.slots.length)
    (hlc : Vi.pub.lt ≤ lc) (hep : Vi.pub.epLogN = 8) (hpow : 2 ^ clog2 Vi.pub.inEpWords = Vi.pub.inEpWords)
    (hroot : ∀ a, 1 < a → (Block.absAt (τ.take a) 1).bind abRdIn = some s.inRoot)
    (k : Fin C.dR) (i : Fin C.n)
    (hT : Vi.pub.tokens ≤ k.val * 2 ^ 8 + i.val) (hx0 : k.val * 2 ^ 8 + i.val < Vi.pub.inEpWords)
    (hnz : (C.decodeIn (ops Lg s) 768).1 (C.place k) i ≠ 0) :
    StgDoomAtV U key domain P0 Pof m hdrLen (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) hostOf
      (Exec.Block.absOfC (chainEncB key domain hs L hL)) F
      (sshΦIC U hbij tag h64 P0 Vi n0 hdrLen m lc h Q e rA rH (jCsIOI U jcsEv xJ ipos epX))
      dg eI Λ G Lg τ := by
  subst hC
  have ho : ops Lg s = epxOps (Hdr := Hdr) tag L h64 key domain hs hL abRdIn 11 Rr (N := 2 ^ 11) Lg s :=
    eq_of_heq (hops Lg s)
  rw [ho] at hnz
  obtain ⟨x0, hx0d⟩ : ∃ x0, x0 = k.val * 2 ^ 8 + i.val := ⟨_, rfl⟩
  rw [← hx0d] at hT hx0
  have hiLt : i.val < 2 ^ 8 := i.isLt
  have hk : x0 / 2 ^ 8 = k.val := by
    rw [hx0d, Nat.add_comm, Nat.add_mul_div_right _ _ (by norm_num), Nat.div_eq_of_lt hiLt, zero_add]
  have hi : x0 % 2 ^ 8 = i.val := by
    rw [hx0d, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hiLt]
  have hR : x0 / 2 ^ 8 < Rr := by rw [hk, ← hPlace k]; exact (place k).isLt
  have e1 : (epTokenCommit Rr dR hpos place msg msg_place pad salt path (ClsStmt.inRoot (Hdr := Hdr)) tagc).place k
      = ⟨x0 / 2 ^ 8, hR⟩ :=
    Fin.ext (by show (place k).val = x0 / 2 ^ 8; rw [hPlace k, hk])
  have e2 : i = ⟨x0 % 2 ^ 8, Nat.mod_lt _ (Nat.two_pow_pos 8)⟩ := Fin.ext hi.symm
  rw [e1, e2] at hnz
  exact jz_hdzW_gen U hbij tag h64 hU key domain hs hL P0 Vi Pof hPof n0 hdrLen m lc h Q e rA rH xJ ipos epX Rr
    (epUxV tag L h64 key domain hs hL Rr) hepX hostOf F dg eI Λ G Lg τ s.inRoot hP hgeom hgt hslots hlc hep hpow hroot
    x0 hT hx0 hR (fun hd x hx hrx =>
      epUxV_nz tag L h64 key domain hs hL Rr dR hpos place msg msg_place pad salt path (ClsStmt.inRoot (Hdr := Hdr))
        tagc s.inRoot Lg hd x hx hrx ⟨x0 / 2 ^ 8, hR⟩ _ (Nat.mod_lt _ (Nat.two_pow_pos 8)) hnz)

end Gen

/-! ## 2. On J's run -/

section Run

open ZK60.J ZK60.J.Run ZK60.J.Blk ZK60.Exec.Block
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.InCSat (jcsi_ΛI)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunEp (endpointClaim endpointClaim_spec)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunRd (jcsr_inc_rd)
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
variable {SrcC FP Blk WideClaims JointProof : Type} {Hdr : Type}

/-- **The classifier header shows the statement's input root at position `1`** on every transcript starting with it. -/
theorem jz_hroot_hdr (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr) (H : HIn → Dig) (t0 : Tr) (suffix : List Op) :
    ∀ a, 1 < a → (Block.absAt ((opTrace H t0 (clsHdrOf hw s ++ suffix)).take a) 1).bind abRdIn = some s.inRoot := by
  intro a ha
  rw [ssh_absAt_take _ _ 1 ha]
  have hx : Block.absAt (opTrace H t0 (clsHdrOf hw s ++ suffix)) 1 = some (abExpMsg (hw s.hdr).inDig s.inRoot) := rfl
  rw [hx, Option.bind_some, abRdIn_expMsg]

/-- **On J's run the header shows the input root** at position `1` (any operation tail after the bind prefix). -/
theorem jz_hroot {Vi : IncV} {p : RtPart} {epRoot : Dig} {Vo : OutcV}
    {E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
    {J : ℕ → JParams SrcC FP} {tags : Role → MTag} {cfg : BlockCfg} {first : SrcC → FirstBlock FP} {l : ℕ}
    {segs : (QB L → Dig) → List (List UInt8)}
    (key : Option Dig) (domain : List UInt8)
    (Rt : JRt key domain L E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo))
    (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr) (hhdr : Rt.hdr = clsHdrOf hw s) (mS : ℕ → ℕ) {G : QB L → Dig}
    (T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT J tags cfg first l segs G) (rest : List Op) :
    ∀ a, 1 < a → (Block.absAt ((opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
      (Rt.preOps mS T 0 ++ rest)).take a) 1).bind abRdIn = some s.inRoot := by
  obtain ⟨rest', hp⟩ := JRt.preOps_bindPre Rt mS T 0
  unfold JRt.bindPre at hp
  rw [hhdr, List.append_assoc] at hp
  rw [hp, List.append_assoc]
  exact jz_hroot_hdr hw s (liftH G) (Tr.newKeyed (liftH G) domain key) _

/-- **THE ZERO-PADDING DOOM ON J'S RUN**: on a trace of J's accepted run, IN-C's reading at the run's transcript exists,
and a decoded input data-row word that is not a token position and is non-zero (read from the log `Lg G` at the
statement's input root) dooms IN-C there, at J's installed endpoint semantics (`endpointClaim`). The conclusion is
`RunEp.jcsr_inc_doom_run_cl`'s. -/
theorem jz_doom_run (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL20 : 2 ^ 20 ≤ L) (U : K)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hU : U ^ 2 = algebraMap GF K 7) (tag : MTag) (h64 : 64 ≤ L)
    (Rp : ZK60.RunShape.ClassifyRunPublicP shieldS0) (P0 : Block.BlockParams) (Vi : IncV)
    (p : RtPart) (cx0 : IncCtx) (epRoot : Dig) (Vo : OutcV)
    (Epad : Fin Rp.inp.V → (Fin 12 → Bool) → GF)
    (n0 rA rH : ℕ) (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    {E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
    {J : ℕ → JParams SrcC FP} {tags : Role → MTag} {cfg : BlockCfg} {first : SrcC → FirstBlock FP} {l : ℕ}
    {segs : (QB L → Dig) → List (List UInt8)}
    (Rt : JRt key domain L E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo))
    (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr) (hhdr : Rt.hdr = clsHdrOf hw s)
    (hin : ∀ seg : JInSeg Vi p, Rt.inOps seg
      = stpsOps (ZK60.ProtocolClassify.rtPartStps (jIncPart p) (jIncData Vi cx0 seg.1)))
    (hm : incHeadDraws Vi.pub = 15)
    (hP : ∀ ch, StgSame P0 (Vi.bp (incCtx Vi.pub ch)))
    (hgt : ∀ ch, (Vi.bp (incCtx Vi.pub ch)).geom.slots.length = (Vi.bp (incCtx Vi.pub ch)).geom.terms.length)
    (hgeom : ∀ ch k, k < (Vi.bp (incCtx Vi.pub ch)).geom.slots.length →
      1 ≤ (Block.slotShape (Vi.bp (incCtx Vi.pub ch)) k).2.2)
    (hsl : 3 ≤ P0.geom.slots.length) (hlt : Vi.pub.lt ≤ ogStage.lc) (htok : Vi.pub.tokens = 128)
    (hep : Vi.pub.epLogN = 8) (hpow : 2 ^ clog2 Vi.pub.inEpWords = Vi.pub.inEpWords)
    (hlw8 : clog2 Vi.pub.inEpWords = 8)
    (hostOf : ℕ → List (ℕ × ℕ)) (F : StgVw L → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K)
    (eI : ℕ) (Lg : (QB L → Dig) → List (QB L × Dig)) (mS : ℕ → ℕ) {G : QB L → Dig}
    (T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT J tags cfg first l segs G)
    (hcan : Block.CoreCanon T.inSeg.1.core) (rest : List Op) (hrest : ∀ op ∈ rest, op.len ≤ L)
    -- the word: not a token position, decoded non-zero
    (k : Fin 1) (i : Fin (2 ^ 8)) (hnt : ¬ ∃ t, shdP_epPos t = (k, i))
    (hnz : ((shdP_cin Hdr tag).decodeIn
      (epxOps (Hdr := Hdr) tag L h64 key domain hs hL abRdIn 11 6 (N := 2 ^ 11) (Lg G) s) 768).1
        ((shdP_cin Hdr tag).place k) i ≠ 0) :
    (∃ ch rs, StgRd key domain L (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (Rt.hdr.length + 4)
        (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) G
        (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (Rt.preOps mS T 0 ++ rest))
        (Rt.bindPre T ++ jIncFrameOps Vi) T.inSeg.1.core ch rs)
      ∧ StgDoomAtV U key domain P0 (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (Rt.hdr.length + 4)
        (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) hostOf (Exec.Block.absOfC (chainEncB key domain hs L hL)) F
        (sshΦIC U hbij tag h64 P0 Vi n0 (Rt.hdr.length + 4) 15 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH
          (jCsIOI U jcsEv xJ Rt.rootPos (endpointClaim tag L h64 key domain hs hL U)))
        sshDgI eI (jcsi_ΛI U tag h64 Rp.inp Vi.pub Epad (Rt.hdr.length + 4) xJ Rt.rootPos) G (Lg G)
        (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (Rt.preOps mS T 0 ++ rest)) := by
  refine ⟨?_, ?_⟩
  · rw [← hm]
    exact jcsr_inc_rd hL20 Vi p cx0 epRoot Vo Rt hin mS T hcan rest hrest
  have hk0 : k.val = 0 := Nat.lt_one_iff.mp k.isLt
  have hi_ge : 128 ≤ i.val := by
    by_contra hlt
    have hlt' : i.val < 128 := by omega
    exact hnt ⟨⟨i.val, hlt'⟩, Prod.ext (Fin.ext hk0.symm) (Fin.ext rfl)⟩
  have hW : Vi.pub.inEpWords = 256 := by rw [← hpow, hlw8]; norm_num
  have hT : Vi.pub.tokens ≤ k.val * 2 ^ 8 + i.val := by rw [htok, hk0]; omega
  have hx0 : k.val * 2 ^ 8 + i.val < Vi.pub.inEpWords := by
    have := i.isLt
    rw [hW, hk0]
    omega
  exact jz_hdzW_ops U hbij tag h64 hU key domain hs hL P0 Vi (fun ch => Vi.bp (incCtx Vi.pub ch)) (fun _ => rfl) n0
    (Rt.hdr.length + 4) 15 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH 6 1 shdP_epPos_injective shdP_epPlace
    shdP_epPlace_val (epxMsg 6 1 shdP_epPlace shdP_epPos)
    (epxMsg_place 6 1 shdP_epPlace shdP_epPos shdP_epPlace_injective) EpxSalt.pads EpxSalt.salts EpxSalt.paths tag
    (shdP_cin Hdr tag) rfl (epxOps (Hdr := Hdr) tag L h64 key domain hs hL abRdIn 11 6 (N := 2 ^ 11))
    (fun _ _ => HEq.rfl) xJ Rt.rootPos (endpointClaim tag L h64 key domain hs hL U)
    (endpointClaim_spec tag L h64 key domain hs hL U) hostOf F sshDgI eI
    (jcsi_ΛI U tag h64 Rp.inp Vi.pub Epad (Rt.hdr.length + 4) xJ Rt.rootPos) G (Lg G) _ s hP hgeom hgt (by omega) hlt
    hep hpow (jz_hroot key domain Rt hw s hhdr mS T rest) k i hT hx0 hnz

end Run

/-! ## 3. Non-vacuity -/

/-- The word `(0, 128)` is not a token position (the premise `hnt` is satisfiable). -/
theorem jz_word_off : ¬ ∃ t, shdP_epPos t = ((⟨0, by omega⟩ : Fin 1), (⟨128, by norm_num⟩ : Fin (2 ^ 8))) := by
  rintro ⟨t, ht⟩
  have h := congrArg (fun x => x.2.val) ht
  have h128 : t.val < 128 := t.isLt
  simp only [shdP_epPos] at h
  omega

/-- The word `(0, 0)` is a token position (the premise `hnt` is load-bearing: it fails there). -/
theorem jz_word_on : ∃ t, shdP_epPos t = ((⟨0, by omega⟩ : Fin 1), (⟨0, by norm_num⟩ : Fin (2 ^ 8))) :=
  ⟨⟨0, by decide⟩, rfl⟩

/-- The component's non-vacuity (gate convention): the word premise holds at `(0, 128)` and fails at `(0, 0)`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Fin 1 × Fin (2 ^ 8)
  premises w := ¬ ∃ t, shdP_epPos t = w
  honestAccepts _ := ∃ t, shdP_epPos t = ((⟨0, by omega⟩ : Fin 1), (⟨0, by norm_num⟩ : Fin (2 ^ 8)))

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(⟨0, by omega⟩, ⟨128, by norm_num⟩), jz_word_off, jz_word_on⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.ZeroDoomJ
