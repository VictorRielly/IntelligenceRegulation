/-
D102 step 7, lane J7 tower soundness, record item 6, first part (session 15): **the statement conjunct of
`first_fs_adapt3`'s event at J's statement reader, on every acceptance at ANY first rung.**

At the bridgeH interface the block's parameters are `jcJpH J fH G = { J with first := fH (liftH G) }`: the first rung
depends on the oracle. `first_fs_adapt3`'s statement reader `J.xOf₁` must not: `ClaimsRd.clJ` is defined from `JAccW`
at ONE parameter set, whose last conjunct (the tower) reads `first`. Here the reader reads only the parts of an
acceptance that do not involve `first`:

* `JAccC` (header length, J's LogUp challenges, the W16R2 slot loop: `JAccW` without `JBlockAcc`'s verifier run, `M`
  and the tower), **`jAccC_of_W`** (every `JAccW` at `{ J with first := f }`, any `f`, gives `JAccC` at `J`);
  **`accC_eq`** (`TrAgree.accW_eq`'s proof, which uses only these parts), `accC_eq_of_rd_prefix` (as
  `ClaimsRd.acc_eq_of_rd_prefix`), `ConsC`, `consC_acc_eq`, **`clJC`** (the header-only reader by choice) and
  **`clJC_run`**: on every acceptance at every first rung `f` whose reading is a prefix of the header, `clJC` returns
  its accumulator; `not_consC_nil`, `clJC_nil`.
* `prefix_take_of_le`, **`rdJ_cChain_take`** (with `RunChainCover.cChain_prefix`) (the block
  run's reading is a prefix of the chain's first `a₁` entries when the heads start with the block run's heads and
  `a₁` covers J's operations through `M`).
* **`log_pre`** (the log of the step run of the adaptive prover of `A.bind k`, e.g. `wrapG A ..`, starts with `A`'s
  log), so `vxLog` on it is `vxLog_run`'s table.
* **`stmt_J`**: on an acceptance `JAccW` at `{ J with first := f }`, a false source statement of `evFirstSrc` (the
  tower claims of `acc` false of `VxJ (cutsOf ..) (rootsOf ..)`) is a false bind statement at
  `xOfJP key labA labH hdrLen (hdrLen + 10) (clJC ..)` on the chain's first `a₁` entries, with the log of any run
  that starts with `A`'s log.

No probability bound. Witness `nonVacuity`: at the closure lane's fixture parameters no triple is consistent with the
empty header, so `clJC` returns `{}` there (its fallback branch).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.PosRd
import ZK60Formal.Lib.SegmentRun.JTowerSound.WinExec
import ZK60Formal.RunChainCover

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTower

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.B6b.TowerExec (Role NIt NItB nestEncB FirstBlock)
open ZK60.Circuit (GF)

/-! ## 1. The core of an acceptance, free of the first rung -/

section Core

variable {L : ℕ} {SrcC FP : Type}

/-- **The core of J's acceptance**: the header length, J's LogUp challenges and the W16R2 slot loop (no verifier run,
no `M`, no tower: nothing that reads `J.first`). -/
def JAccC (key : Option Dig) (domain : List UInt8) (J : JParams SrcC FP) (hdrLen : ℕ) (G : QB L → Dig) (o : JOut)
    (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc) : Prop :=
  o.1.1.length = hdrLen
    ∧ bga = (jBga (liftH G) J o.2 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) o.1.1)).1
    ∧ ∃ t4, slotsLoop (liftH G) J.P bga.1 bga.2.1 bga.2.2 [] 0 o.2.slots {}
        (jHdr (liftH G) J o.2 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) o.1.1)) = .ok (rs, acc, t4)

/-- **Every acceptance at any first rung has its core at `J`.** -/
theorem jAccC_of_W (key : Option Dig) (domain : List UInt8) (J : JParams SrcC FP) (f : SrcC → FirstBlock FP)
    (k hdrLen : ℕ) (G : QB L → Dig) (o : JOut) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (h : JAccW key domain { J with first := f } k hdrLen G o bga rs acc) : JAccC key domain J hdrLen G o bga rs acc := by
  obtain ⟨⟨hl, -⟩, hb, t4, -, -, -, hloop, -⟩ := h
  exact ⟨hl, hb, t4, hloop⟩

/-- **Equal readings give equal accumulators, on the core** (`accW_eq`'s proof: it reads only the core). -/
theorem accC_eq (key : Option Dig) (domain : List UInt8) (J : JParams SrcC FP) (hdrLen : ℕ) (G G' : QB L → Dig)
    (o o' : JOut) (bga bga' : Fp2 × Fp2 × Fp2) (rs rs' : List SlotRec) (acc acc' : Acc)
    (hW : JAccC key domain J hdrLen G o bga rs acc) (hW' : JAccC key domain J hdrLen G' o' bga' rs' acc')
    (hhdr : o'.1.1 = o.1.1) (hroot : jRootOps J.srcA J.srcH o'.2 = jRootOps J.srcA J.srcH o.2)
    (hsl : o'.2.slots = o.2.slots)
    (hu : runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (o.1.1 ++ jRootOpsA J.srcA o.2)
      = runOps (liftH G') (Tr.newKeyed (liftH G') domain key) (o.1.1 ++ jRootOpsA J.srcA o.2))
    (htr : opTrace (liftH G) (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (o.1.1 ++ jRootOpsA J.srcA o.2))
        ([.squeeze, .squeeze, .squeeze] ++ jRootOpsH J.srcH o.2 ++ fullOps J.P 0 o.2.slots)
      = opTrace (liftH G') (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (o.1.1 ++ jRootOpsA J.srcA o.2))
        ([.squeeze, .squeeze, .squeeze] ++ jRootOpsH J.srcH o.2 ++ fullOps J.P 0 o.2.slots)) :
    acc' = acc := by
  obtain ⟨-, hbga, t4, hloop⟩ := hW
  obtain ⟨-, hbga', t4', hloop'⟩ := hW'
  obtain ⟨hA', -⟩ := jRootOps_parts J.srcA J.srcH o'.2 o.2 hroot
  have h1 := htr
  simp only [List.cons_append, List.nil_append] at h1
  obtain ⟨e1, h2⟩ := sq_step (liftH G) (liftH G') _ _ _ rfl rfl h1
  obtain ⟨e2, h3⟩ := sq_step (liftH G) (liftH G') _ _ _ rfl rfl h2
  obtain ⟨e3, h4⟩ := sq_step (liftH G) (liftH G') _ _ _ rfl rfl h3
  obtain ⟨hHr, hfull, -⟩ := ops_same (liftH G) (liftH G') _ (jRootOpsH J.srcH o.2) (fullOps J.P 0 o.2.slots) h4
  have hb : bga' = bga := by
    rw [hbga, hbga', jBga_eq, jBga_eq, hhdr, hA', ← runOps_append, ← runOps_append, ← hu]
    simp only [Tr.challengeFp2]
    rw [← e1, ← e2, ← e3]
  have hw : jHdr (liftH G) J o.2 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) o.1.1)
      = runOps (liftH G) (((((runOps (liftH G) (Tr.newKeyed (liftH G) domain key)
          (o.1.1 ++ jRootOpsA J.srcA o.2)).squeeze (liftH G)).2.squeeze (liftH G)).2.squeeze (liftH G)).2)
        (jRootOpsH J.srcH o.2) := by
    rw [jHdr_eq, ← runOps_append, jRootOps, ← List.append_assoc, runOps_append, runOps_append]
    rfl
  have hw' : jHdr (liftH G') J o'.2 (runOps (liftH G') (Tr.newKeyed (liftH G') domain key) o'.1.1)
      = runOps (liftH G) (((((runOps (liftH G) (Tr.newKeyed (liftH G) domain key)
          (o.1.1 ++ jRootOpsA J.srcA o.2)).squeeze (liftH G)).2.squeeze (liftH G)).2.squeeze (liftH G)).2)
        (jRootOpsH J.srcH o.2) := by
    rw [jHdr_eq, ← runOps_append, hhdr, hroot, jRootOps, ← List.append_assoc, runOps_append, ← hu, runOps_append]
    show runOps (liftH G') (((((runOps (liftH G) (Tr.newKeyed (liftH G) domain key)
          (o.1.1 ++ jRootOpsA J.srcA o.2)).squeeze (liftH G')).2.squeeze (liftH G')).2.squeeze (liftH G')).2)
        (jRootOpsH J.srcH o.2) = _
    rw [← e1, ← e2, ← e3]
    exact hHr.symm
  rw [hw', hb, hsl] at hloop'
  rw [hw] at hloop
  rw [slotsLoop_agree (liftH G) (liftH G') J.P _ _ _ o.2.slots [] 0 {} _ _ hloop hfull] at hloop'
  simp only [Except.ok.injEq, Prod.mk.injEq] at hloop'
  exact hloop'.2.1.symm

variable {J : JParams SrcC FP} (pr : JMProf J)

/-- **Readings in prefix order give equal accumulators, on the core** (as `acc_eq_of_rd_prefix`). -/
theorem accC_eq_of_rd_prefix (key : Option Dig) (domain : List UInt8) (off : Option Dig → UInt64) (hdrLen : ℕ)
    (G G' : QB L → Dig) (o o' : JOut) (bga bga' : Fp2 × Fp2 × Fp2) (rs rs' : List SlotRec) (acc acc' : Acc)
    (hW : JAccC key domain J hdrLen G o bga rs acc) (hW' : JAccC key domain J hdrLen G' o' bga' rs' acc')
    (h : rdJ pr key domain off G o <+: rdJ pr key domain off G' o') : acc' = acc := by
  have hp := map_prefix_of_inj _ (keyE_inj key off) _ _ h
  obtain ⟨Z, hX, htr⟩ := opTrace_prefix _ _ _ _ _ _ hp
  rw [stpsOps_vSJ, stpsOps_vSJ] at hX
  have hl : o.1.1.length = o'.1.1.length := by rw [hW.1, hW'.1]
  obtain ⟨h1, h2, h3, -⟩ := allOpsM_prefix J.P J.srcA J.srcH o o' pr.S Z hl hX.symm
  rw [stpsOps_vSJ] at htr
  have hs : jAllOps J.P J.srcA J.srcH o ++ Link.stpsOps (Link.mStps pr.S o.2.maskOpen)
      = (o.1.1 ++ jRootOpsA J.srcA o.2) ++ (([.squeeze, .squeeze, .squeeze] ++ jRootOpsH J.srcH o.2
        ++ fullOps J.P 0 o.2.slots) ++ Link.stpsOps (Link.mStps pr.S o.2.maskOpen)) := by
    simp only [jAllOps, jRootOps, List.append_assoc]
  rw [hs] at htr
  have hne : o.1.1 ++ jRootOpsA J.srcA o.2 ≠ [] := by
    intro he
    have := congrArg List.length he
    rw [List.length_append, jRootOpsA_length] at this
    simp at this
  obtain ⟨op, a, hoa⟩ := List.exists_cons_of_ne_nil hne
  rw [hoa] at htr
  obtain ⟨hu, hrest⟩ := ops_start (liftH G) (liftH G') (Tr.newKeyed (liftH G) domain key)
    (Tr.newKeyed (liftH G') domain key) rfl rfl op a _ htr
  rw [← hoa] at hu hrest
  obtain ⟨-, -, htr'⟩ := ops_same (liftH G) (liftH G') _ _ _ hrest
  exact accC_eq key domain J hdrLen G G' o o' bga bga' rs rs' acc acc' hW hW' h1.symm h2.symm h3.symm hu htr'

/-- **Consistency with a header, on the core**: `JAccC` holds and the reading is a prefix of the header. -/
def ConsC (key : Option Dig) (domain : List UInt8) (off : Option Dig → UInt64) (hdrLen : ℕ)
    (hdr : List (TItem × Dig)) (x : (QB L → Dig) × JOut × Acc) : Prop :=
  (∃ bga rs, JAccC key domain J hdrLen x.1 x.2.1 bga rs x.2.2) ∧ rdJ pr key domain off x.1 x.2.1 <+: hdr

/-- **Uniqueness, on the core.** -/
theorem consC_acc_eq (key : Option Dig) (domain : List UInt8) (off : Option Dig → UInt64) (hdrLen : ℕ)
    (hdr : List (TItem × Dig)) (x x' : (QB L → Dig) × JOut × Acc) (hx : ConsC pr key domain off hdrLen hdr x)
    (hx' : ConsC pr key domain off hdrLen hdr x') : x.2.2 = x'.2.2 := by
  obtain ⟨⟨bga, rs, hW⟩, hp⟩ := hx
  obtain ⟨⟨bga', rs', hW'⟩, hp'⟩ := hx'
  rcases le_total (rdJ pr key domain off x.1 x.2.1).length (rdJ pr key domain off x'.1 x'.2.1).length with hle | hle
  · exact (accC_eq_of_rd_prefix pr key domain off hdrLen _ _ _ _ _ _ _ _ _ _ hW hW'
      (List.prefix_of_prefix_length_le hp hp' hle)).symm
  · exact accC_eq_of_rd_prefix pr key domain off hdrLen _ _ _ _ _ _ _ _ _ _ hW' hW
      (List.prefix_of_prefix_length_le hp' hp hle)

/-- **J's claims reader on the core** (free of the first rung): the accumulator of any triple consistent with the
header (by choice), `{}` when there is none. It reads the header only. -/
noncomputable def clJC (key : Option Dig) (domain : List UInt8) (off : Option Dig → UInt64) (hdrLen : ℕ)
    (hdr : List (TItem × Dig)) : Acc :=
  haveI := Classical.propDecidable (∃ x : (QB L → Dig) × JOut × Acc, ConsC pr key domain off hdrLen hdr x)
  if h : ∃ x : (QB L → Dig) × JOut × Acc, ConsC pr key domain off hdrLen hdr x then (Classical.choose h).2.2
  else {}

/-- **The reader returns the executable's accumulator at every first rung**: on an acceptance at
`{ J with first := f }` whose reading is a prefix of the header. -/
theorem clJC_run (key : Option Dig) (domain : List UInt8) (off : Option Dig → UInt64) (k hdrLen : ℕ)
    (f : SrcC → FirstBlock FP) (hdr : List (TItem × Dig)) (G : QB L → Dig) (o : JOut) (bga : Fp2 × Fp2 × Fp2)
    (rs : List SlotRec) (acc : Acc) (hW : JAccW key domain { J with first := f } k hdrLen G o bga rs acc)
    (hp : rdJ pr key domain off G o <+: hdr) :
    clJC (L := L) pr key domain off hdrLen hdr = acc := by
  have hx : ConsC pr key domain off hdrLen hdr (G, o, acc) :=
    ⟨⟨bga, rs, jAccC_of_W key domain J f k hdrLen G o bga rs acc hW⟩, hp⟩
  have hex : ∃ x : (QB L → Dig) × JOut × Acc, ConsC pr key domain off hdrLen hdr x := ⟨_, hx⟩
  unfold clJC
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact consC_acc_eq pr key domain off hdrLen hdr _ _ (Classical.choose_spec hex) hx

/-- No triple is consistent with the empty header, on the core: every reading has `M`'s entries. -/
theorem not_consC_nil (key : Option Dig) (domain : List UInt8) (off : Option Dig → UInt64) (hdrLen : ℕ)
    (x : (QB L → Dig) × JOut × Acc) : ¬ ConsC pr key domain off hdrLen [] x := by
  rintro ⟨-, hp⟩
  have h0 := congrArg List.length (List.prefix_nil.mp hp)
  rw [rdJ, List.length_map, opTrace_length, stpsOps_vSJ, List.length_append, Link.stpsOps_mStps_length] at h0
  simp at h0

/-- The core reader at the empty header is `{}`. -/
theorem clJC_nil (key : Option Dig) (domain : List UInt8) (off : Option Dig → UInt64) (hdrLen : ℕ) :
    clJC (L := L) pr key domain off hdrLen [] = {} := by
  unfold clJC
  rw [dite_eq_right_of_eq_false (eq_false (fun ⟨x, hx⟩ => not_consC_nil pr key domain off hdrLen x hx))]

end Core

/-! ## 2. The block run's reading on the chain -/

section Chain

/-- A prefix of a list is a prefix of its first `n` entries when it has at most `n` entries. -/
theorem prefix_take_of_le {α : Type} (l m : List α) (n : ℕ) (hp : l <+: m) (hn : l.length ≤ n) : l <+: m.take n :=
  List.prefix_take_iff.mpr ⟨hp, hn⟩

variable (R : List UInt8 → Bool) (L : ℕ) (off : Option Dig → UInt64) (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J)

/-- **The block run's reading is a prefix of the chain's first `a₁` entries** when the heads start with the block
run's heads (J's operations through `M` followed by any steps `Y`) and `a₁` covers J's operations through `M`. -/
theorem rdJ_cChain_take (G : QB L → Dig) (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (hW64 : ∀ k, W k ≤ 2 ^ 64) (o : JOut)
    (Y : List Link.Stp) (r : List (NItB R L)) (hok : Link.StpOK (fun c => W (c + off key)) 0 (vSJ pr o ++ Y))
    (hfit : ∀ it ∈ opItems 0 (Link.stpsOps (vSJ pr o ++ Y)), NIt.Fits R L (.std key it)) (a₁ : ℕ)
    (ha : (Link.stpsOps (vSJ pr o)).length ≤ a₁) :
    rdJ pr key domain off G o <+: (cChain (nestEncB R key domain hs L hL) (toTK R L off) (stepsK R L off W hW hW64) G
      (nHeads R L key 0 (vSJ pr o ++ Y) ++ r)).take a₁ := by
  have hb := (blockRun_nest R L off key domain hs hL G W hW hW64 _ hok hfit).2
  have h1 : rdJ pr key domain off G o <+: cChain (nestEncB R key domain hs L hL) (toTK R L off)
      (stepsK R L off W hW hW64) G (nHeads R L key 0 (vSJ pr o ++ Y)) := by
    rw [hb]
    exact rdJ_prefix pr key domain off G o Y
  refine prefix_take_of_le _ _ a₁ (h1.trans (ZK60.ProtocolClassify.cChain_prefix _ _ _ G _ r)) ?_
  rw [rdJ, List.length_map, opTrace_length]
  exact ha

end Chain

/-! ## 3. The log of the step run of the adaptive prover starts with the block prover's log -/

section Log

/-- **The step run of the adaptive prover of `A.bind k` logs `A`'s log first** (`wrapG A ..` is `A.bind _`). -/
theorem log_pre {It Q D α β : Type} (C : ChainEnc It Q D) (S : Steps It) (hd : α × List It → List It)
    (A : OC Q D β) (k : β → OC Q D α) (nxt : α → List (It × D) → Option It) (n : ℕ) (H : Q → D) :
    ∃ R, ((C.stepRun S hd (adaptOC C S (A.bind k) nxt n)).runLog H).2 = (A.runLog H).2 ++ R := by
  unfold ChainEnc.stepRun adaptOC
  rw [OC.runLog_bind, OC.runLog_bind, OC.runLog_bind]
  simp only [List.append_assoc]
  exact ⟨_, rfl⟩

end Log

/-! ## 4. The statement conjunct -/

section Stmt

variable {K : Type} [Field K] [Algebra GF K] {μ : Type} [Fintype μ] {kr : ℕ}
variable (tags : Role → MTag) (L : ℕ) (h64 : 64 ≤ L)
variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J)

/-- **The statement conjunct of `first_fs_adapt3`'s event at J's reader, on every acceptance at every first rung**:
on `JAccW` at `{ J with first := f }` of the block prover's output, when the run's reading is a prefix of the chain's
first `a₁` entries and the log starts with the block prover's log, a false source statement of `evFirstSrc` (the
tower claims of `acc` false of the run's table `VxJ (cutsOf ..) (rootsOf ..)`) is a false bind statement at
`xOfJP key labA labH hdrLen (hdrLen + 10) (clJC ..)` read on the chain's first `a₁` entries. -/
theorem stmt_J {h : ℕ} (A : OC (QB L) Dig JOut) (nA dA dH : ℕ) (pos : Fin (2 ^ h) → ℕ) (rows : ℕ)
    (coef : Cm → Block.ZClaim → (Fin kr → Bool) → μ → K) (U : K) (wT : ℕ) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (off : Option Dig → UInt64)
    (k hdrLen : ℕ) (f : SrcC → FirstBlock FP) (G : QB L → Dig) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec)
    (acc : Acc) (hW : JAccW key domain { J with first := f } k hdrLen G (A.run G) bga rs acc)
    (chain : List (TItem × Dig)) (a₁ : ℕ) (hp : rdJ pr key domain off G (A.run G) <+: chain.take a₁)
    (Plog R : List (QB L × Dig)) (hP : Plog = (A.runLog G).2 ++ R)
    (enc : (μ → K) →ₗ[K] (Fin (2 ^ h) → K)) (e : ℕ) (hn : (towerClaims J.P acc).length ≤ wT)
    (hsrc : ¬ ZK60.B6b.FirstSrcGood enc e (towerC coef J.P acc) (towerV U J.P acc)
      (VxJ tags L h64 nA dA dH pos kr rows (cutsOf key domain hs hL A G) (rootsOf (A.run G).2))) :
    ¬ ZK60.B6b.FirstSrcGood enc e
      (datLog tags L h64 A (absDigC (chainEncB key domain hs L hL)) nA dA dH pos rows (CfJ coef J.P wT)
        (vfJ U J.P wT) aRJ hRJ Plog
        (xOfJP key labA labH hdrLen (hdrLen + 10) (clJC (L := L) pr key domain off hdrLen) (chain.take a₁))).C
      (datLog tags L h64 A (absDigC (chainEncB key domain hs L hL)) nA dA dH pos rows (CfJ coef J.P wT)
        (vfJ U J.P wT) aRJ hRJ Plog
        (xOfJP key labA labH hdrLen (hdrLen + 10) (clJC (L := L) pr key domain off hdrLen) (chain.take a₁))).v
      (datLog tags L h64 A (absDigC (chainEncB key domain hs L hL)) nA dA dH pos rows (CfJ coef J.P wT)
        (vfJ U J.P wT) aRJ hRJ Plog
        (xOfJP key labA labH hdrLen (hdrLen + 10) (clJC (L := L) pr key domain off hdrLen) (chain.take a₁))).V := by
  have hl : (A.run G).1.1.length = hdrLen := hW.1.1
  have ha := posRoot_A pr key domain off G (A.run G) (chain.take a₁) hp
  have hh := posRoot_H pr key domain off G (A.run G) (chain.take a₁) hp
  rw [hl] at ha hh
  refine not_src_xOfJP tags L h64 A (absDigC (chainEncB key domain hs L hL)) nA dA dH pos rows coef U J.P wT key
    labA labH hdrLen (hdrLen + 10) (clJC (L := L) pr key domain off hdrLen) Plog (chain.take a₁) _ _ ha hh enc e acc _
    (clJC_run pr key domain off k hdrLen f _ G (A.run G) bga rs acc hW hp) ?_ hn hsrc
  rw [hP]
  exact vxLog_run tags L h64 nA dA dH pos kr rows key domain hs hL A G R

end Stmt

end ZK60.Lib.SegmentRun.JTower

namespace ZK60.Lib.SegmentRun.JTowerSound.StmtJ

open ZK60.Exec ZK60.Exec.Block ZK60.J.Blk ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.ClaimsRd (crPr)

/-- The component's non-vacuity (gate convention): at the closure lane's fixture parameters `ncJP`/`crPr`
(`L = 256`, no key, zero offset) no triple is consistent with the empty header on the core, and the core reader
returns `{}` there (its fallback branch). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ∀ x : (QB 256 → Dig) × JOut × Acc, ¬ ConsC crPr none [] (fun _ => 0) 0 [] x
  honestAccepts _ := clJC (L := 256) crPr none [] (fun _ => 0) 0 [] = {}

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), not_consC_nil crPr none [] (fun _ => 0) 0, clJC_nil crPr none [] (fun _ => 0) 0⟩

end ZK60.Lib.SegmentRun.JTowerSound.StmtJ
