/-
Deterministic parts of the honest refusal cover. Actual native /2
allows zero batching and fold weights. Exclude those draws as failure
sites without replacing the open arithmetic bounds by a global premise.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.WideExec
import ZK60Formal.B6bTowerExecSpec
import ZK60Formal.HonestOpenM

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.NativeRefusal

open ZK60.Exec ZK60.J ZK60.J.Run ZK60.B6b.TowerExec

/-- Including at zero, the native tower uses exactly one squeeze. -/
theorem drawField_allowZero (H : HIn → Dig) (t : Tr) :
    drawField H t true = some (t.challengeFp2 H) := rfl

theorem drawFields_allowZero (H : HIn → Dig) (n : ℕ) (t : Tr) :
    drawFields H t n true = some (t.challengeFp2Vec H n) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => simp [drawFields, drawField_allowZero, Tr.challengeFp2Vec, ih]

/-- After statement admission, the /2 block bind has no random
refusal event. The actual returned sample count is the one in the
native absorber, including the H balance's zero value. -/
theorem bindBlock_keyed_total (H : HIn → Dig) (key : Dig) (t : Tr) (ar hr : Dig)
    (va vh : List Fp2) (profileKey : Dig) (hkey : t.key = some profileKey) :
    ∃ outer anchor ws, bindBlock H key t ar hr va vh true = some (outer, anchor, ws) ∧
      ws.length = va.length + vh.length := by
  let ta := t.absorb H (ascii "b6b-source-bat-a-root") ar.toList
  let th := ta.absorb H (ascii "b6b-source-bat-h-root") hr.toList
  let tva := th.absorbFp2 H (ascii "b6b-source-bat-a-values") va
  let tvh := tva.absorbFp2 H (ascii "b6b-source-bat-h-values") vh
  let draws := tvh.challengeFp2Vec H (va.length + vh.length)
  let z0 := Tr.newTagged H (ascii "b6b-source-bat-outer-anchor") key
  let z1 := z0.absorb H (ascii "b6b-outer-profile-key") profileKey.toList
  let z2 := z1.absorb H (ascii "b6b-outer-state") draws.2.state.toList
  let z3 := z2.absorbU64 H (ascii "b6b-outer-counter") draws.2.counter
  refine ⟨draws.2, z3.state, draws.1, ?_, ZK60.HonestOpen.chalVec_length H _ _⟩
  simp [bindBlock, hkey, drawFields_allowZero, tvh, tva, th, ta, draws, z0, z1, z2, z3]

/-- Just the field checks in `advance`, independent of successful
serialization. A canonical zero point is an admissible challenge. -/
theorem advance_challenge_total (H : HIn → Dig) (m : Fp2 × Fp2) (target : Fp2) (t : Tr)
    (h0 : canon m.1 = true) (h1 : canon m.2 = true) : (advance H m target t).isSome = true := by
  have hc : ∀ tr : Tr, canon (tr.challengeFp2 H).1 = true := fun tr =>
    (canon_iff _).2 (canon_challengeFp2Of (tr.squeeze H).1)
  simp [advance, h0, h1, hc]

private theorem canon_fromCensus (x : Word2) (hx : canonical x) : canon (fromW2 x) = true := by
  unfold canonical at hx
  have hf : ZK60.Circuit.gP < UInt64.size := by decide
  have h0 := Nat.lt_trans hx.1 hf
  have h1 := Nat.lt_trans hx.2 hf
  simp [canon, fromW2, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt h1, P64_toNat, hx.1, hx.2]

private theorem projectedSpecs (c : Census) (w : List SiteJ) (hw : WideExec.projectWide c = some w) :
    w.length = sites ∧ ∀ q ∈ w.zipIdx, q.1.layoutOk = true ∧ q.1.kind = some q.2 ∧ canon q.1.value = true := by
  unfold WideExec.projectWide at hw
  split at hw
  · rename_i hm
    have hInv := (WideExec.censusIsIndexed_iff c).mp hm.2
    have he : c.map WideExec.projectSite = w := Option.some.inj hw
    subst w
    refine ⟨by simpa using hm.1, ?_⟩
    rintro ⟨x, i⟩ hx
    have hg := List.mem_zipIdx_iff_getElem?.mp hx
    have hi : i < c.length := by
      by_contra! hni
      rw [List.getElem?_map, List.getElem?_eq_none_iff.mpr hni] at hg
      cases hg
    rw [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.some.injEq] at hg
    change WideExec.projectSite c[i] = x at hg
    subst x
    obtain ⟨_, hsite, _, _, _, _, _, _, hval, _⟩ := (hInv i hi).1
    exact ⟨rfl, by simp [WideExec.projectSite, hsite], canon_fromCensus _ hval⟩
  · cases hw

private theorem absorbSitesTotal (H : HIn → Dig) (xs : List (SiteJ × ℕ)) (t : Tr)
    (hi : ∀ q ∈ xs, q.1.layoutOk = true ∧ q.1.kind = some q.2 ∧ canon q.1.value = true) :
    ∃ tr, xs.foldlM (m := Option) (fun tr q => do
        guard (q.1.layoutOk = true ∧ q.1.kind = some q.2)
        guard (canon q.1.value = true)
        pure (absorbSite H tr q.2 q.1)) t = some tr := by
  induction xs generalizing t with
  | nil => exact ⟨t, rfl⟩
  | cons q xs ih =>
    obtain ⟨hl, hk, hc⟩ := hi q List.mem_cons_self
    obtain ⟨out, hout⟩ := ih (absorbSite H t q.2 q.1) (fun a ha => hi a (List.mem_cons_of_mem q ha))
    exact ⟨out, by simpa [List.foldlM_cons, hl, hk, hc] using hout⟩

/-- A projected, accepted census and the installed transcript key
suffice for the real J bind. This removes a separate 54-weight
zero-draw term from any refusal bound for /2. -/
theorem bindJoint_projected_total (H : HIn → Dig) (key : Dig) (G : JointGeo) (t : Tr) (root : Dig)
    (profileKey : Dig) (hkey : t.key = some profileKey) (c : Census) (w : List SiteJ)
    (hw : WideExec.projectWide c = some w) :
    ∃ parent child weights, bindJoint H key G sites t root w = some (parent, child, weights) ∧
      weights.length = sites := by
  obtain ⟨hLen, hspec⟩ := projectedSpecs c w hw
  let t0 := t.absorb H (ascii "joint-classifier-final-source-root") root.toList
  let t1 := t0.absorbU64 H (ascii "joint-classifier-final-site-count") (UInt64.ofNat w.length)
  obtain ⟨t2, h2⟩ := absorbSitesTotal H w.zipIdx t1 hspec
  let draws := t2.challengeFp2Vec H w.length
  let ch0 := Tr.newTagged H (ascii jointOpening) key
  let ch1 := ch0.absorb H (ascii "joint-classifier-outer-key") profileKey.toList
  let ch2 := ch1.absorb H (ascii "joint-classifier-outer-anchor") draws.2.state.toList
  let ch3 := ch2.absorbU64 H (ascii "joint-classifier-outer-draw-count") draws.2.counter
  let ch4 := ch3.absorb H (ascii "joint-classifier-bound-source") root.toList
  let ch5 := ch4.absorb H (ascii "joint-classifier-source-shape") G.src.bytes
  let ch6 := ch5.absorb H (ascii "joint-classifier-w2-shape") G.later.w2.bytes
  let ch7 := ch6.absorb H (ascii "joint-classifier-w3-shape") G.later.w3.bytes
  let ch8 := ch7.absorb H (ascii "joint-classifier-w4-shape") G.later.w4.bytes
  refine ⟨draws.2, ch8, draws.1, ?_, (ZK60.HonestOpen.chalVec_length H _ _).trans hLen⟩
  simp only [t1, t0, hLen, Option.bind_eq_bind, Option.pure_def] at h2
  simp [bindJoint, hkey, hLen, drawFields_allowZero, draws, ch0, ch1, ch2, ch3, ch4, ch5, ch6, ch7, ch8]
  rw [h2]
  rfl

private def zeroHash : HIn → Dig := fun _ => ⟨List.replicate 32 0, by simp⟩
private def zeroKey : Dig := ⟨List.replicate 32 5, by simp⟩

/-- Force exact zero challenges, not just a successful nonzero fixture.
The /2 draw sequence survives and the old zero-refusing policy rejects. -/
private def zeroPolicy (allow : Bool) : Option (List Fp2) :=
  (drawFields zeroHash (Tr.newTagged zeroHash [] zeroKey) 3 allow).map Prod.fst

theorem zeroPolicy_fixture : zeroPolicy true = some [Fp2.zero, Fp2.zero, Fp2.zero] ∧ zeroPolicy false = none := by
  decide +kernel

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Bool
  premises allow := allow = true
  honestAccepts allow := zeroPolicy allow = some [Fp2.zero, Fp2.zero, Fp2.zero]

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨true, rfl, zeroPolicy_fixture.1⟩

end ZK60.Lib.SegmentRun.JHonest.NativeRefusal
