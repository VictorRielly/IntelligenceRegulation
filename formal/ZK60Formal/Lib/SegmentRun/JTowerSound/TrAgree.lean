/-
D102 step 7, lane J7 tower soundness, the claims reader by option (A), piece A3 (session 14): **J's W16R2 slot
loop's accumulator depends only on the operations and the trace.**

Two hash functions whose traces of the same operations from the same transcript agree make the executable verifier
compute the same thing: every hash query it asks is a chain link of those operations. Here, by the executable's own
structure (no oracle-computation model needed):

* `runOps_agree`, `cvec_agree` (`challenge_fp2_vec`), `scLoop_agree`, `scVerify_agree` (the sumcheck verdict and
  transcript, on every outcome);
* `scLoop_ok_tr`, `scVerify_ok_tr` (an accepting sumcheck leaves `runOps` of its rounds' operations; no degree
  premise), `slotStep_ok_tr`;
* **`slotStep_agree`** (an accepting slot under `H` is the same accepting slot under `H'`, through the closure lane's
  `jcSlotStep_eq`: the slot is `jcSlotStepX` of its oracle reads), **`slotsLoop_agree`** (the same for the loop);
* **`accW_eq`**: two acceptances `JAccW` (two oracles, two outputs) with equal headers, root operations and slot
  proofs, whose runs agree after the header and `absorb_source(A)`/`M` and whose traces agree from there through the
  slots, have equal accumulators.

No probability bound. Witness `nonVacuity`: `slotsLoop_agree` at the empty slot list (its accepting premise holds,
so its conclusion is reached), and `cvec_agree` at `0` draws.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.HdrParse
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SrcRep

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTower

open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcRep (jcSlotStep_eq jcCt jcSv jcClaimed)

section Agree

variable (H H' : HIn → Dig)

/-- Equal traces give equal runs. -/
theorem runOps_agree (t : Tr) (a : List Op) (h : opTrace H t a = opTrace H' t a) : runOps H t a = runOps H' t a := by
  have h' : opTrace H t (a ++ []) = opTrace H' t (a ++ []) := by rw [List.append_nil]; exact h
  exact (ops_same H H' t a [] h').1

/-- **`challenge_fp2_vec`** under two hash functions whose traces of its squeezes agree. -/
theorem cvec_agree : ∀ (n : ℕ) (t : Tr), opTrace H t (drawOps n) = opTrace H' t (drawOps n) →
    t.challengeFp2Vec H n = t.challengeFp2Vec H' n
  | 0, _, _ => rfl
  | n + 1, t, h => by
    have h' : opTrace H t (.squeeze :: drawOps n) = opTrace H' t (.squeeze :: drawOps n) := h
    obtain ⟨e, hr⟩ := sq_step H H' t t (drawOps n) rfl rfl h'
    have ih := cvec_agree n (t.squeeze H).2 hr
    simp only [Tr.challengeFp2Vec, Tr.challengeFp2]
    rw [← e, ih]

theorem scOps_cons (s : List Fp2) (ss : List (List Fp2)) :
    scOps (s :: ss) = .absorb scLabel (s.flatMap Fp2.toBytes) :: .squeeze :: scOps ss := by
  simp [scOps]

/-- **The sumcheck loop** under two hash functions whose traces of its rounds' operations agree (every outcome). -/
theorem scLoop_agree (d : ℕ) : ∀ (ss : List (List Fp2)) (j : ℕ) (c : Fp2) (chs : List Fp2) (t : Tr),
    opTrace H t (scOps ss) = opTrace H' t (scOps ss) → scLoop H d j c chs ss t = scLoop H' d j c chs ss t
  | [], _, _, _, _, _ => rfl
  | s :: ss, j, c, chs, t, h => by
    rw [scOps_cons] at h
    obtain ⟨e1, h1⟩ := ab_step H H' t t scLabel (s.flatMap Fp2.toBytes) _ rfl rfl h
    obtain ⟨e2, h2⟩ := sq_step H H' _ _ (scOps ss) rfl rfl h1
    have ih := fun j c chs => scLoop_agree d ss j c chs _ h2
    simp only [scLoop, Tr.absorbFp2, Tr.challengeFp2]
    rw [← e1, ← e2]
    simp only [ih]

/-- **`sumcheck::verify`** under two hash functions whose traces of its rounds' operations agree. -/
theorem scVerify_agree (claimed : Fp2) (d n : ℕ) (rounds : List (List Fp2)) (t : Tr)
    (h : opTrace H t (scOps rounds) = opTrace H' t (scOps rounds)) :
    scVerify H claimed d n rounds t = scVerify H' claimed d n rounds t := by
  unfold scVerify
  split_ifs
  · rfl
  · exact scLoop_agree H H' d rounds 0 claimed [] t h

/-- An accepting sumcheck loop leaves `runOps` of its rounds' operations (no degree premise). -/
theorem scLoop_ok_tr (d : ℕ) : ∀ (ss : List (List Fp2)) (j : ℕ) (c : Fp2) (chs : List Fp2) (t : Tr)
    (x : Fp2 × List Fp2) (t' : Tr), scLoop H d j c chs ss t = (.ok x, t') → t' = runOps H t (scOps ss)
  | [], _, _, _, t, x, t', h => by
    simp only [scLoop, Prod.mk.injEq] at h
    rw [← h.2]
    rfl
  | s :: ss, j, c, chs, t, x, t', h => by
    simp only [scLoop] at h
    split_ifs at h with h1
    · simp at h
    · split at h
      · split_ifs at h with h2
        · simp at h
        · rw [scLoop_ok_tr d ss _ _ _ _ x t' h, scOps_cons]
          rfl
      · simp at h

/-- **An accepting `sumcheck::verify` leaves `runOps` of its rounds' operations** (no degree premise). -/
theorem scVerify_ok_tr (claimed : Fp2) (d n : ℕ) (rounds : List (List Fp2)) (t : Tr) (x : Fp2 × List Fp2)
    (h : (scVerify H claimed d n rounds t).1 = .ok x) :
    (scVerify H claimed d n rounds t).2 = runOps H t (scOps rounds) := by
  unfold scVerify at h ⊢
  split_ifs at h ⊢ with hn
  exact scLoop_ok_tr H d rounds 0 claimed [] t x _ (Prod.ext h rfl)

/-- **An accepting slot leaves `runOps` of its operations** (no degree premise). -/
theorem slotStep_ok_tr (P : BlockParams) (s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc) (t : Tr) (r : SlotRec)
    (acc' : Acc) (t' : Tr) (h : slotStep H P s hist sp acc t = .ok (r, acc', t')) :
    t' = runOps H t (slotPreOps P s sp ++ scOps sp.rounds ++ [termOp sp]) := by
  obtain ⟨df, -, -, hsv, ht', -⟩ := slotStep_ok H P s hist sp acc t r acc' t' h
  rw [ht', scVerify_ok_tr H _ _ _ _ _ _ hsv, runOps_append, runOps_append]
  rfl

theorem slotPre_split (P : BlockParams) (s : ℕ) (sp : SlotProof) :
    slotPreOps P s sp = drawOps (P.draws s) ++ (.absorb labPbSlot (le64 (UInt64.ofNat s)) :: .squeeze ::
      .absorb labPbScalar ([sp.scalar].flatMap Fp2.toBytes) :: []) := rfl

/-- **One accepting slot transfers**: an accepting slot under `H` is the same accepting slot under `H'` when the
traces of its operations agree. -/
theorem slotStep_agree (P : BlockParams) (s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc) (t : Tr)
    (res : SlotRec × Acc × Tr) (hok : slotStep H P s hist sp acc t = .ok res)
    (h : opTrace H t (slotPreOps P s sp ++ scOps sp.rounds ++ [termOp sp])
      = opTrace H' t (slotPreOps P s sp ++ scOps sp.rounds ++ [termOp sp])) :
    slotStep H' P s hist sp acc t = .ok res := by
  obtain ⟨r, acc', t'⟩ := res
  obtain ⟨df, hdf, hcl, hsv0, -, -⟩ := slotStep_ok H P s hist sp acc t r acc' t' hok
  rw [List.append_assoc] at h
  obtain ⟨hpre, hpost, hpreT⟩ := ops_same H H' t _ _ h
  obtain ⟨-, htm, hsc⟩ := ops_same H H' _ (scOps sp.rounds) [termOp sp] hpost
  rw [slotPre_split] at hpreT
  obtain ⟨-, hrest, hdr0⟩ := ops_same H H' t _ _ hpreT
  rw [runOps_drawOps] at hrest
  obtain ⟨hA, h2⟩ := ab_step H H' _ _ _ _ _ rfl rfl hrest
  obtain ⟨hS, -⟩ := sq_step H H' _ _ _ rfl rfl h2
  have hdr : t.challengeFp2Vec H' (P.draws s) = t.challengeFp2Vec H (P.draws s) := (cvec_agree H H' _ t hdr0).symm
  have hct : jcCt H' P s t = jcCt H P s t := by
    simp only [jcCt, hdr, Tr.absorbU64, Tr.challengeFp2]
    rw [← hA, ← hS]
  have hT4 : (jcCt H P s t).2.absorbFp2 H labPbScalar [sp.scalar] = runOps H t (slotPreOps P s sp) := by
    rw [runOps_slotPreOps]
    rfl
  have hT4' : (jcCt H' P s t).2.absorbFp2 H' labPbScalar [sp.scalar] = runOps H t (slotPreOps P s sp) := by
    rw [hpre, runOps_slotPreOps]
    rfl
  have hjc : jcClaimed P s hist sp acc (t.challengeFp2Vec H (P.draws s)).1 = r.claimed := by
    simp only [jcClaimed, hdf, hcl]
  have hJ : jcSv H P s hist sp acc t = scVerify H r.claimed (slotShape P s).2.2
      ((slotShape P s).1 + (slotShape P s).2.1) sp.rounds (runOps H t (slotPreOps P s sp)) := by
    unfold jcSv
    rw [hT4, hjc]
  have hsv : jcSv H' P s hist sp acc t = jcSv H P s hist sp acc t := by
    unfold jcSv
    rw [hdr, hT4', hT4]
    exact (scVerify_agree H H' _ _ _ _ _ hsc).symm
  have ht6 : (jcSv H P s hist sp acc t).2.absorbFp2 H' labPbTerm sp.terms
      = (jcSv H P s hist sp acc t).2.absorbFp2 H labPbTerm sp.terms := by
    rw [hJ, scVerify_ok_tr H _ _ _ _ _ _ hsv0]
    have htm' : opTrace H (runOps H (runOps H t (slotPreOps P s sp)) (scOps sp.rounds))
        (.absorb labPbTerm (sp.terms.flatMap Fp2.toBytes) :: [])
        = opTrace H' (runOps H (runOps H t (slotPreOps P s sp)) (scOps sp.rounds))
          (.absorb labPbTerm (sp.terms.flatMap Fp2.toBytes) :: []) := htm
    exact (ab_step H H' _ _ _ _ _ rfl rfl htm').1.symm
  rw [jcSlotStep_eq H', hsv, hct, hdr, ht6, ← jcSlotStep_eq H]
  exact hok

/-- **The accepting slot loop transfers**: an accepting slot loop under `H` is the same accepting loop under `H'`
when the traces of the slots' operations agree. -/
theorem slotsLoop_agree (P : BlockParams) (b g a : Fp2) : ∀ (sps : List SlotProof) (recs : List SlotRec) (j : ℕ)
    (acc : Acc) (t : Tr) (res : List SlotRec × Acc × Tr), slotsLoop H P b g a recs j sps acc t = .ok res →
    opTrace H t (fullOps P j sps) = opTrace H' t (fullOps P j sps) → slotsLoop H' P b g a recs j sps acc t = .ok res
  | [], _, _, _, _, _, hok, _ => hok
  | sp :: sps, recs, j, acc, t, res, hok, h => by
    simp only [slotsLoop] at hok ⊢
    cases hs : slotStep H P j (histOf b g a recs) sp acc t with
    | error e =>
      rw [hs] at hok
      cases hok
    | ok x =>
      obtain ⟨r, acc', t'⟩ := x
      rw [hs] at hok
      have ht' := slotStep_ok_tr H P j _ sp acc t r acc' t' hs
      rw [fullOps] at h
      obtain ⟨-, hrest, hslot⟩ := ops_same H H' t _ _ h
      rw [slotStep_agree H H' P j _ sp acc t _ hs hslot]
      rw [← ht'] at hrest
      exact slotsLoop_agree P b g a sps (recs ++ [r]) (j + 1) acc' t' res hok hrest

end Agree

section AccW

variable {L : ℕ} {SrcC FP : Type}

/-- **Equal readings give equal accumulators** (A3): two acceptances `JAccW` (oracles `G`, `G'`, outputs `o`, `o'`)
with equal headers, root operations and slot proofs, whose transcripts agree after the header and
`absorb_source(A)`/`M` (`hu`) and whose traces agree from there through the slots (`htr`), have equal accumulators. -/
theorem accW_eq (key : Option Dig) (domain : List UInt8) (J : JParams SrcC FP) (k hdrLen : ℕ) (G G' : QB L → Dig)
    (o o' : JOut) (bga bga' : Fp2 × Fp2 × Fp2) (rs rs' : List SlotRec) (acc acc' : Acc)
    (hW : JAccW key domain J k hdrLen G o bga rs acc) (hW' : JAccW key domain J k hdrLen G' o' bga' rs' acc')
    (hhdr : o'.1.1 = o.1.1) (hroot : jRootOps J.srcA J.srcH o'.2 = jRootOps J.srcA J.srcH o.2)
    (hsl : o'.2.slots = o.2.slots)
    (hu : runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (o.1.1 ++ jRootOpsA J.srcA o.2)
      = runOps (liftH G') (Tr.newKeyed (liftH G') domain key) (o.1.1 ++ jRootOpsA J.srcA o.2))
    (htr : opTrace (liftH G) (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (o.1.1 ++ jRootOpsA J.srcA o.2))
        ([.squeeze, .squeeze, .squeeze] ++ jRootOpsH J.srcH o.2 ++ fullOps J.P 0 o.2.slots)
      = opTrace (liftH G') (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (o.1.1 ++ jRootOpsA J.srcA o.2))
        ([.squeeze, .squeeze, .squeeze] ++ jRootOpsH J.srcH o.2 ++ fullOps J.P 0 o.2.slots)) :
    acc' = acc := by
  obtain ⟨-, hbga, t4, t5, bytes, t', hloop, -⟩ := hW
  obtain ⟨-, hbga', t4', t5', bytes', t'', hloop', -⟩ := hW'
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

end AccW

end ZK60.Lib.SegmentRun.JTower

namespace ZK60.Lib.SegmentRun.JTowerSound.TrAgree

open ZK60.Exec ZK60.Exec.Block ZK60.Lib.SegmentRun.JTower ZK60.Lib.SegmentRun.JTowerSound.HdrParse

/-- The fixture's slot loop: at `JBlockRel.oneSlotP` with the empty slot list, the loop accepts at once. -/
theorem nv_loop : slotsLoop nvH0 ZK60.J.Blk.oneSlotP Fp2.zero Fp2.zero Fp2.zero [] 0 [] {} nvT = .ok ([], {}, nvT) :=
  rfl

/-- The component's non-vacuity (gate convention): at the empty slot list the accepting premise of
`slotsLoop_agree` holds (`nv_loop`), so its conclusion is reached (`slotsLoop_agree` applied, with `H = H'`); and
`cvec_agree` at `0` draws. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := slotsLoop nvH0 ZK60.J.Blk.oneSlotP Fp2.zero Fp2.zero Fp2.zero [] 0 [] {} nvT = .ok ([], {}, nvT)
  honestAccepts _ := slotsLoop nvH0 ZK60.J.Blk.oneSlotP Fp2.zero Fp2.zero Fp2.zero [] 0 [] {} nvT = .ok ([], {}, nvT)
    ∧ nvT.challengeFp2Vec nvH0 0 = nvT.challengeFp2Vec nvH0 0

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), nv_loop, slotsLoop_agree nvH0 nvH0 ZK60.J.Blk.oneSlotP _ _ _ [] [] 0 {} nvT _ nv_loop rfl,
    cvec_agree nvH0 nvH0 0 nvT rfl⟩

end ZK60.Lib.SegmentRun.JTowerSound.TrAgree
