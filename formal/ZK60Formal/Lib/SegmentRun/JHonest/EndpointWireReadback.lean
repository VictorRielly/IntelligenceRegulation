/-
Parametric endpoint wire readback for J8 (IN-C and OUT-C) plus installed-shape
`ProverCommit` mask-width checks (`huw`).

1. `decodeJointOut_of_encode` / `decodeJointOutBytes_of_encode`: full parametric
   OUT-C wire roundtrip pairing `OutWire.encodeInstalledJOut` + `RetainedFrontier.packOut`
   with `OutWire.decodeJointOut` + `RetainedFrontier.expandOut`, using
   `RetainedFrontier.packOut_restores`, `OutWire.jDecOpens_three`, and `decodeStage_enc`.
2. `emitJIn_readback`: bridges `Bookends.emitJIn` + `ReadbackEndpoints.writtenInc_replay`
   + `InWire.decodeInstalledJIn_of_encode` to both the independent IN-C wire decoder
   (keeping the statement's `epRoot` distinct from the bound J root) and `jIncVerify` + `pushAll`.
3. `emitJOut_readback`: bridges `Bookends.emitJOut` + `ReadbackEndpoints.writtenOutc_replay`
   + `decodeJointOut_of_encode` + `InstalledProducer.attachVerified` to both the independent
   OUT-C wire decoder and `jOutcVerify` + `pushAll` + `finishCensusProjection` + `jointVerifyX`.
4. `shield3bOutJointGeo_huw` & `proverCommit_installed_huw`: discharges the `huw`
   (`maskWords ≤ width`) premise of `ProverCommit.commitRowsWith_total` / `commit_after_switch`
   for all installed Shield 3B joint-tower shapes.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.ReadbackEndpoints
import ZK60Formal.Lib.SegmentRun.JHonest.InstalledProducer
import ZK60Formal.Lib.SegmentRun.JHonest.ProverCommit

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.EndpointWireReadback

open ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.B6b.TowerExec (Role Shp JointGeo jointWireLen decodeJoint jointVerifyX)

/-! ## 1. Parametric OUT-C wire roundtrip (`encodeInstalledJOut` ↔ `decodeJointOut`) -/

private theorem jTake_append {n : ℕ} (l r : List UInt8) (h : l.length = n) :
    jTake n (l ++ r) = .ok (l, r) := by
  subst h
  simp [jTake]

private theorem flatMap_const_len_ep {α β : Type} (f : α → List β) (k : ℕ) (xs : List α)
    (h : ∀ x ∈ xs, (f x).length = k) : (xs.flatMap f).length = xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy)), List.length_cons, Nat.succ_mul]
    omega

private theorem encFp2s_len_ep (v : List Fp2) : (encFp2s v).length = v.length * 16 :=
  flatMap_const_len_ep Fp2.toBytes 16 v (fun x _ => Block.fp2_toBytes_length x)

private theorem encCol_len_ep (c : Column) (rows depth : ℕ)
    (hr : c.col.length = rows) (hp : c.path.length = depth) :
    (encColumn c).length = 8 + rows * 8 + 32 + depth * 32 := by
  have h1 : (c.col.flatMap Fp.toBytes).length = rows * 8 := by
    rw [← hr]
    exact flatMap_const_len_ep Fp.toBytes 8 c.col (fun x _ => by simp [Fp.toBytes, le64_length])
  have h2 : (c.path.flatMap (fun d => d.toList)).length = depth * 32 := by
    rw [← hp]
    exact flatMap_const_len_ep (fun d : Dig => d.toList) 32 c.path (fun d _ => d.2)
  have hs : c.salt.toList.length = 32 := c.salt.2
  simp only [encColumn, List.length_append, le64_length, h1, h2, hs]
  omega

private theorem encSlots_len_ep :
    ∀ (ps : List SlotProof) (ss : List (ℕ × ℕ × ℕ)) (ts : List ℕ),
      ps.length = ss.length → ss.length = ts.length →
      (∀ (i : ℕ) (p : SlotProof) (s : ℕ × ℕ × ℕ) (t : ℕ), ps[i]? = some p → ss[i]? = some s →
        ts[i]? = some t → p.rounds.length = s.1 + s.2.1 ∧ (∀ r ∈ p.rounds, r.length = s.2.2 + 1) ∧ p.terms.length = t) →
      (ps.flatMap encSlot).length = ((ss.zip ts).map Block.slotLen).sum
  | [], [], [], _, _, _ => rfl
  | p :: ps, s :: ss, t :: ts, h1, h2, h => by
    have h0 := h 0 p s t rfl rfl rfl
    have hr : (p.rounds.flatMap encFp2s).length = (s.1 + s.2.1) * ((s.2.2 + 1) * 16) := by
      rw [← h0.1]
      exact flatMap_const_len_ep encFp2s ((s.2.2 + 1) * 16) p.rounds (fun r hr' => by rw [encFp2s_len_ep, h0.2.1 r hr'])
    have ht : (encFp2s p.terms).length = t * 16 := by rw [encFp2s_len_ep, h0.2.2]
    have hslot : (encSlot p).length = Block.slotLen (s, t) := by
      simp only [encSlot, Block.slotLen, List.length_append, Block.fp2_toBytes_length, hr, ht]
      ring
    have ih := encSlots_len_ep ps ss ts (by simpa using h1) (by simpa using h2)
      (fun i p' s' t' hp hs ht' => h (i + 1) p' s' t' hp hs ht')
    simp only [List.flatMap_cons, List.zip_cons_cons, List.map_cons, List.sum_cons, List.length_append, hslot, ih]
  | [], _ :: _, _, h1, _, _ => by cases h1
  | _ :: _, [], _, h1, _, _ => by cases h1
  | _ :: _, _ :: _, [], _, h2, _ => by cases h2

private theorem rdJHeader_out_enc (binding start : Dig) (rest : List UInt8) :
    ZK60.J.Blk.rdJHeader (blocks + 2) outIndex binding start
      (ZK60.J.Blk.jMagic ++ (binding.toList ++ (le64 (UInt64.ofNat segments) ++
        (le64 (UInt64.ofNat outIndex) ++ (start.toList ++ rest))))) = .ok ((), rest) := by
  unfold ZK60.J.Blk.rdJHeader
  rw [Block.Rd.bnd_of_ok (Block.Rd.guard_enc (c := blocks + 2 ≤ outIndex) _ (by decide)),
    Block.Rd.bnd_of_ok (rdBytes_enc ZK60.J.Blk.jMagic _ 8 rfl),
    Block.Rd.bnd_of_ok (rdDig_enc binding _),
    Block.Rd.bnd_of_ok (rdU64_enc _ _),
    Block.Rd.bnd_of_ok (rdU64_enc _ _),
    Block.Rd.bnd_of_ok (rdDig_enc start _)]
  exact Block.Rd.guard_enc _ (by simp [segments])

/-- **Parametric OUT-C wire roundtrip**: for any hash `H`, tags `tag`, stage geometry `g`,
joint tower geometry `J`, canonical shaped segment `s` whose three opening groups' first
columns authenticate to `s.core.maskRoot`, `s.core.aRoot`, `s.core.hRoot`, and any attached
joint tower bytes decoding under `decodeJoint J`, every accepted `encodeInstalledJOut` frame
decodes back via `decodeJointOut` to `(s, ⟨jointBytes, first, tail⟩, endTag)`. -/
theorem decodeJointOut_of_encode (H : HIn → Dig) (tag : MTag) (g : StageGeom) (J : JointGeo)
    (s : StageSeg) (jointBytes : List UInt8) (binding start endTag : Dig) (wire : List UInt8)
    (first : ZK60.B6b.TowerExec.LaterP) (tail : ZK60.B6b.TowerExec.LaterTail)
    (hgt : g.g.slots.length = g.g.terms.length)
    (hdom : g.g.maskDom ≤ 2 ^ 64) (henc : g.g.blk.encCols ≤ 2 ^ 64)
    (hcan : CoreCanon s.core) (hsh : CoreShape g.g s.core)
    (hJoint : decodeJoint J jointBytes = some (first, tail))
    (hM0 : InWire.FirstColRoot H tag g.g.maskPath s.core.maskOpen.columns s.core.maskRoot)
    (hA0 : InWire.FirstColRoot H tag g.g.blk.path s.core.aOpen.columns s.core.aRoot)
    (hH0 : InWire.FirstColRoot H tag g.g.blk.path s.core.hOpen.columns s.core.hRoot)
    (h : OutWire.encodeInstalledJOut g J (RetainedFrontier.packOut H tag g) s jointBytes binding start endTag = .ok wire) :
    OutWire.decodeJointOut g J (RetainedFrontier.expandOut H tag g) binding start wire =
      .ok (s, ⟨jointBytes, first, tail⟩, endTag) := by
  unfold OutWire.encodeInstalledJOut at h
  split at h
  · cases h
  · rename_i hgeomNot
    have hgeom : OutWire.jOutWireGeomOk g = true := by simpa using hgeomNot
    split at h
    · cases h
    · rename_i hBClNot
      have hBCl : s.bRoot = none ∧ s.closes = [] := by
        have h1 : s.bRoot.isSome = false ∧ s.closes.isEmpty = true := by
          simpa [Bool.or_eq_true] using hBClNot
        refine ⟨?_, List.isEmpty_iff.mp h1.2⟩
        cases hbr : s.bRoot
        · rfl
        · simp [hbr] at h1
      obtain ⟨hBNone, hClNil⟩ := hBCl
      split at h
      · cases h
      · rename_i hJLenNot
        have hJLen : jointBytes.length = jointWireLen J := by simpa using hJLenNot
        dsimp only at h
        split at h
        · cases h
        · rename_i hPlainLenNot
          have hPlainLen : (encStage g binding start s endTag).length = g.len := by simpa using hPlainLenNot
          simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at h
          obtain ⟨⟨lead, afterLead⟩, hTakeL, ⟨mPlain, afterM⟩, hTakeM, cm, hPackM,
            ⟨aPlain, afterA⟩, hTakeA, ca, hPackA, ⟨hPlain, afterH⟩, hTakeH, ch, hPackH,
            ⟨endB, ending⟩, hTakeE, h⟩ := h
          split at h
          · cases h
          · rename_i hFinNot
            have hFinParts : ending = [] ∧
                (lead ++ cm ++ ca ++ ch ++ jointBytes ++ endB).length ≤ OutWire.jOutWireLimit g J := by
              simpa [Bool.or_eq_true] using hFinNot
            have hWireLim : ¬ OutWire.jOutWireLimit g J < (lead ++ cm ++ ca ++ ch ++ jointBytes ++ endB).length :=
              Nat.not_lt.mpr hFinParts.2
            have hWireEq : wire = lead ++ cm ++ ca ++ ch ++ jointBytes ++ endB := by
              simpa [pure, Except.pure] using (Except.ok.inj h).symm
            subst hWireEq
            have hgeomParts : g.total = segments ∧ g.index = outIndex ∧ g.magic = ZK60.J.Blk.jMagic ∧
                g.hasB = false ∧ g.closes = [] := by
              simpa [OutWire.jOutWireGeomOk, Bool.and_eq_true, List.isEmpty_iff, and_assoc] using hgeom
            obtain ⟨hTot, hIdx, hMag, hHasB, hGClNil⟩ := hgeomParts
            obtain ⟨hsl, hslot, hmq, hmp, hmc, hmcol, hah, haG, hhG, haR, hhR⟩ := hsh
            -- Decompose encStage g binding start s endTag
            let headBytes := g.magic ++ (binding.toList ++ (le64 (UInt64.ofNat g.total) ++
              (le64 (UInt64.ofNat g.index) ++ start.toList)))
            let bodyBytes := s.core.aRoot.toList ++ (s.core.hRoot.toList ++
              (s.core.maskRoot.toList ++ s.core.slots.flatMap encSlot))
            let plainM := encMask s.core.maskOpen
            let plainA := encHiding s.core.aOpen
            let plainH := encHiding s.core.hOpen
            have hStageEq : encStage g binding start s endTag =
                (headBytes ++ bodyBytes) ++ (plainM ++ (plainA ++ (plainH ++ endTag.toList))) := by
              simp [encStage, encCore, headBytes, bodyBytes, plainM, plainA, plainH,
                hBNone, encOpt, hClNil, List.append_assoc]
            have hHeadLen : headBytes.length = ZK60.J.Blk.runHeader := by
              simp only [headBytes, List.length_append, hMag, le64_length, ZK60.J.Blk.runHeader]
              have hb : binding.toList.length = 32 := binding.2
              have hs : start.toList.length = 32 := start.2
              have hm : ZK60.J.Blk.jMagic.length = 8 := rfl
              omega
            have hSlotsLen : (s.core.slots.flatMap encSlot).length = g.g.slotsLen :=
              encSlots_len_ep s.core.slots g.g.slots g.g.terms hsl hgt hslot
            have hBodyLen : bodyBytes.length = OutWire.jOutWirePrefix g - ZK60.J.Blk.runHeader := by
              simp only [bodyBytes, List.length_append, hSlotsLen, OutWire.jOutWirePrefix]
              have ha : s.core.aRoot.toList.length = 32 := s.core.aRoot.2
              have hh : s.core.hRoot.toList.length = 32 := s.core.hRoot.2
              have hm : s.core.maskRoot.toList.length = 32 := s.core.maskRoot.2
              omega
            have hLeadLen : (headBytes ++ bodyBytes).length = OutWire.jOutWirePrefix g := by
              rw [List.length_append, hHeadLen, hBodyLen]
              simp only [OutWire.jOutWirePrefix]
              omega
            have hMLen : plainM.length = g.g.maskLen := by
              have hmc' : (s.core.maskOpen.columns.flatMap encColumn).length =
                  g.g.maskChecks * (8 + g.g.mRows * 8 + 32 + g.g.maskPath * 32) := by
                rw [← hmc]
                exact flatMap_const_len_ep encColumn _ s.core.maskOpen.columns (fun col hc =>
                  encCol_len_ep col g.g.mRows g.g.maskPath (hmcol col hc).2.1 (hmcol col hc).2.2)
              simp only [plainM, encMask, Geom.maskLen, List.length_append, encFp2s_len_ep, hmq, hmp, hmc']
              ring
            have hALen : plainA.length = g.g.blk.openingLen g.g.aGroups g.g.aRows := by
              have haSh := hah s.core.aOpen (by simp)
              have hgv : (s.core.aOpen.groupVecs.flatMap encFp2s).length = g.g.aGroups * (g.g.blk.vec * 16) := by
                rw [← haG]
                exact flatMap_const_len_ep encFp2s (g.g.blk.vec * 16) s.core.aOpen.groupVecs
                  (fun v hv => by rw [encFp2s_len_ep, haSh.2.1 v hv])
              have hac : (s.core.aOpen.columns.flatMap encColumn).length =
                  g.g.blk.checks * (8 + g.g.aRows * 8 + 32 + g.g.blk.path * 32) := by
                rw [← haSh.2.2.1]
                exact flatMap_const_len_ep encColumn _ s.core.aOpen.columns (fun col hc =>
                  encCol_len_ep col g.g.aRows g.g.blk.path (haR col hc) (haSh.2.2.2 col hc).2)
              simp only [plainA, encHiding, Dim.openingLen, List.length_append, hgv, encFp2s_len_ep, haSh.1, hac]
              ring
            have hHLen : plainH.length = g.g.blk.openingLen g.g.hGroups g.g.hRows := by
              have hhSh := hah s.core.hOpen (by simp)
              have hgv : (s.core.hOpen.groupVecs.flatMap encFp2s).length = g.g.hGroups * (g.g.blk.vec * 16) := by
                rw [← hhG]
                exact flatMap_const_len_ep encFp2s (g.g.blk.vec * 16) s.core.hOpen.groupVecs
                  (fun v hv => by rw [encFp2s_len_ep, hhSh.2.1 v hv])
              have hhc : (s.core.hOpen.columns.flatMap encColumn).length =
                  g.g.blk.checks * (8 + g.g.hRows * 8 + 32 + g.g.blk.path * 32) := by
                rw [← hhSh.2.2.1]
                exact flatMap_const_len_ep encColumn _ s.core.hOpen.columns (fun col hc =>
                  encCol_len_ep col g.g.hRows g.g.blk.path (hhR col hc) (hhSh.2.2.2 col hc).2)
              simp only [plainH, encHiding, Dim.openingLen, List.length_append, hgv, encFp2s_len_ep, hhSh.1, hhc]
              ring
            rw [hStageEq, jTake_append (headBytes ++ bodyBytes) _ hLeadLen] at hTakeL
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hTakeL)
            rw [jTake_append plainM _ hMLen] at hTakeM
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hTakeM)
            rw [jTake_append plainA _ hALen] at hTakeA
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hTakeA)
            rw [jTake_append plainH _ hHLen] at hTakeH
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hTakeH)
            have hTakeEnd := jTake_append endTag.toList [] endTag.2
            simp only [List.append_nil] at hTakeEnd
            rw [hTakeEnd] at hTakeE
            obtain ⟨rfl, _⟩ := Prod.mk.inj (Except.ok.inj hTakeE)
            -- Restore M, A, H via RetainedFrontier.packOut_restores
            obtain ⟨cm0, cms, hcmEq, hcmJ, hcmRoot⟩ := hM0
            have hMClr : (encFp2s s.core.maskOpen.q ++ encFp2s s.core.maskOpen.prox).length =
                RetainedFrontier.outClearLen g 0 := by
              simp only [RetainedFrontier.outClearLen, List.length_append, encFp2s_len_ep, hmq, hmp]; omega
            have hMEq : plainM = (encFp2s s.core.maskOpen.q ++ encFp2s s.core.maskOpen.prox) ++
                (encColumn cm0 ++ cms.flatMap encColumn) := by
              simp [plainM, encMask, hcmEq, List.append_assoc]
            have hcmMem : cm0 ∈ s.core.maskOpen.columns := by rw [hcmEq]; exact List.mem_cons_self
            have hReadM := RetainedFrontier.packOut_restores H tag g 0 _ rfl _ _ cm cm0 s.core.maskRoot
              hMClr (hcan.2.1.2.2 cm0 hcmMem) hcmJ
              (hmcol cm0 hcmMem).2.1 (hmcol cm0 hcmMem).2.2 hcmRoot
              (by rw [← hMEq]; exact hPackM)
            obtain ⟨ca0, cas, hcaEq, hcaJ, hcaRoot⟩ := hA0
            have haSh := hah s.core.aOpen (by simp)
            have hAClr : (s.core.aOpen.groupVecs.flatMap encFp2s ++ encFp2s s.core.aOpen.proxVec).length =
                RetainedFrontier.outClearLen g 1 := by
              have hgv : (s.core.aOpen.groupVecs.flatMap encFp2s).length = g.g.aGroups * (g.g.blk.vec * 16) := by
                rw [← haG]
                exact flatMap_const_len_ep encFp2s (g.g.blk.vec * 16) s.core.aOpen.groupVecs
                  (fun v hv => by rw [encFp2s_len_ep, haSh.2.1 v hv])
              simp only [RetainedFrontier.outClearLen, List.length_append, hgv, encFp2s_len_ep, haSh.1]; ring
            have hAEq : plainA = (s.core.aOpen.groupVecs.flatMap encFp2s ++ encFp2s s.core.aOpen.proxVec) ++
                (encColumn ca0 ++ cas.flatMap encColumn) := by
              simp [plainA, encHiding, hcaEq, List.append_assoc]
            have hcaMem : ca0 ∈ s.core.aOpen.columns := by rw [hcaEq]; exact List.mem_cons_self
            have hReadA := RetainedFrontier.packOut_restores H tag g 1 _ rfl _ _ ca ca0 s.core.aRoot
              hAClr (hcan.2.2.1.2.2 ca0 hcaMem) hcaJ
              (haR ca0 hcaMem) (haSh.2.2.2 ca0 hcaMem).2 hcaRoot
              (by rw [← hAEq]; exact hPackA)
            obtain ⟨ch0, chs, hchEq, hchJ, hchRoot⟩ := hH0
            have hhSh := hah s.core.hOpen (by simp)
            have hHClr : (s.core.hOpen.groupVecs.flatMap encFp2s ++ encFp2s s.core.hOpen.proxVec).length =
                RetainedFrontier.outClearLen g 2 := by
              have hgv : (s.core.hOpen.groupVecs.flatMap encFp2s).length = g.g.hGroups * (g.g.blk.vec * 16) := by
                rw [← hhG]
                exact flatMap_const_len_ep encFp2s (g.g.blk.vec * 16) s.core.hOpen.groupVecs
                  (fun v hv => by rw [encFp2s_len_ep, hhSh.2.1 v hv])
              simp only [RetainedFrontier.outClearLen, List.length_append, hgv, encFp2s_len_ep, hhSh.1]; ring
            have hHEq : plainH = (s.core.hOpen.groupVecs.flatMap encFp2s ++ encFp2s s.core.hOpen.proxVec) ++
                (encColumn ch0 ++ chs.flatMap encColumn) := by
              simp [plainH, encHiding, hchEq, List.append_assoc]
            have hchMem : ch0 ∈ s.core.hOpen.columns := by rw [hchEq]; exact List.mem_cons_self
            have hReadH := RetainedFrontier.packOut_restores H tag g 2 _ rfl _ _ ch ch0 s.core.hRoot
              hHClr (hcan.2.2.2.2.2 ch0 hchMem) hchJ
              (hhR ch0 hchMem) (hhSh.2.2.2 ch0 hchMem).2 hchRoot
              (by rw [← hHEq]; exact hPackH)
            -- Run decodeJointOut
            have hWireForm : headBytes ++ bodyBytes ++ cm ++ ca ++ ch ++ jointBytes ++ endTag.toList =
                headBytes ++ (bodyBytes ++ (cm ++ ca ++ ch ++ (jointBytes ++ endTag.toList))) := by
              simp [List.append_assoc]
            have hHeadRd : ZK60.J.Blk.rdJHeader (blocks + 2) outIndex binding start
                (headBytes ++ (bodyBytes ++ (cm ++ ca ++ ch ++ (jointBytes ++ endTag.toList)))) =
                .ok ((), bodyBytes ++ (cm ++ ca ++ ch ++ (jointBytes ++ endTag.toList))) := by
              have hHForm : headBytes = ZK60.J.Blk.jMagic ++ (binding.toList ++
                  (le64 (UInt64.ofNat segments) ++ (le64 (UInt64.ofNat outIndex) ++ start.toList))) := by
                simp [headBytes, hMag, hTot, hIdx]
              rw [hHForm]
              simp only [List.append_assoc]
              exact rdJHeader_out_enc binding start _
            have hDecOpens : jDecOpens (OutWire.jOutRetainedRead g (RetainedFrontier.expandOut H tag g)) 0
                [s.core.maskRoot.toList, s.core.aRoot.toList, s.core.hRoot.toList]
                (cm ++ ca ++ ch ++ (jointBytes ++ endTag.toList)) =
                .ok (plainM ++ plainA ++ plainH, jointBytes ++ endTag.toList) := by
              refine OutWire.jDecOpens_three _ _ _ _ cm ca ch plainM plainA plainH (jointBytes ++ endTag.toList)
                ?_ ?_ ?_
              · simpa [← hMEq, List.append_assoc] using hReadM (ca ++ (ch ++ (jointBytes ++ endTag.toList)))
              · simpa [← hAEq, List.append_assoc] using hReadA (ch ++ (jointBytes ++ endTag.toList))
              · simpa [← hHEq, List.append_assoc] using hReadH (jointBytes ++ endTag.toList)
            have hShFull : CoreShape g.g s.core :=
              ⟨hsl, hslot, hmq, hmp, hmc, hmcol, hah, haG, hhG, haR, hhR⟩
            have hDecStage : decodeStage g binding start (encStage g binding start s endTag) = .ok (s, endTag) :=
              decodeStage_enc g hgt hdom henc (by rw [hMag]; rfl) binding start s endTag hcan hShFull
                (by rw [hBNone, hHasB]; rfl) (by rw [hGClNil, hClNil]; exact .nil) hPlainLen
            have hRebuilt :
                (headBytes ++ (bodyBytes ++ (cm ++ ca ++ ch ++ (jointBytes ++ endTag.toList)))).take
                  ZK60.J.Blk.runHeader ++ (bodyBytes ++ ((plainM ++ plainA ++ plainH) ++ endTag.toList)) =
                encStage g binding start s endTag := by
              rw [List.take_left' hHeadLen, hStageEq]
              simp [List.append_assoc]
            have hTakeA' : jTake 32 bodyBytes =
                .ok (s.core.aRoot.toList, s.core.hRoot.toList ++ (s.core.maskRoot.toList ++ s.core.slots.flatMap encSlot)) :=
              jTake_append s.core.aRoot.toList _ s.core.aRoot.2
            have hTakeH' : jTake 32 (s.core.hRoot.toList ++ (s.core.maskRoot.toList ++ s.core.slots.flatMap encSlot)) =
                .ok (s.core.hRoot.toList, s.core.maskRoot.toList ++ s.core.slots.flatMap encSlot) :=
              jTake_append s.core.hRoot.toList _ s.core.hRoot.2
            have hTakeM' : jTake 32 (s.core.maskRoot.toList ++ s.core.slots.flatMap encSlot) =
                .ok (s.core.maskRoot.toList, s.core.slots.flatMap encSlot) :=
              jTake_append s.core.maskRoot.toList _ s.core.maskRoot.2
            refine OutWire.decodeJointOut_of_eq g J (RetainedFrontier.expandOut H tag g) binding start _ s
              jointBytes first tail endTag hJoint ?_
            unfold OutWire.decodeJOutEndpoint
            rw [hWireForm] at hWireLim ⊢
            simp only [hgeom, Bool.true_eq_false, ↓reduceIte, hWireLim, hHeadRd,
              jTake_append bodyBytes _ hBodyLen, hTakeA', hTakeH', hTakeM', hDecOpens,
              jTake_append jointBytes _ hJLen, hTakeEnd, ne_eq, not_true_eq_false,
              hRebuilt, hDecStage, Bind.bind, Except.bind]

/-- `RunSteps.decodeOut` adapter corollary of `decodeJointOut_of_encode`. -/
theorem decodeJointOutBytes_of_encode (H : HIn → Dig) (tag : MTag) (g : StageGeom) (J : JointGeo)
    (s : StageSeg) (jointBytes : List UInt8) (binding start endTag : Dig) (wire : List UInt8)
    (first : ZK60.B6b.TowerExec.LaterP) (tail : ZK60.B6b.TowerExec.LaterTail)
    (hgt : g.g.slots.length = g.g.terms.length)
    (hdom : g.g.maskDom ≤ 2 ^ 64) (henc : g.g.blk.encCols ≤ 2 ^ 64)
    (hcan : CoreCanon s.core) (hsh : CoreShape g.g s.core)
    (hJoint : decodeJoint J jointBytes = some (first, tail))
    (hM0 : InWire.FirstColRoot H tag g.g.maskPath s.core.maskOpen.columns s.core.maskRoot)
    (hA0 : InWire.FirstColRoot H tag g.g.blk.path s.core.aOpen.columns s.core.aRoot)
    (hH0 : InWire.FirstColRoot H tag g.g.blk.path s.core.hOpen.columns s.core.hRoot)
    (h : OutWire.encodeInstalledJOut g J (RetainedFrontier.packOut H tag g) s jointBytes binding start endTag = .ok wire) :
    OutWire.decodeJointOutBytes g J (RetainedFrontier.expandOut H tag g) wire binding start =
      some (s, jointBytes, endTag) := by
  unfold OutWire.decodeJointOutBytes
  rw [decodeJointOut_of_encode H tag g J s jointBytes binding start endTag wire first tail
    hgt hdom henc hcan hsh hJoint hM0 hA0 hH0 h]

/-! ## 2. Emitted IN-C and OUT-C Bookend Wire + Verifier Readback -/

/-- A successful `Bookends.emitJIn` backed by `OwnedEndpoints.inc` simultaneously satisfies
the independent IN-C wire decoder (authenticating the token group against the statement's
`epRoot`, separate from the bound J root) AND `jIncVerify` + census `pushAll`. -/
theorem emitJIn_readback {Source : Type} (H : HIn → Dig) (stmtD : Dig → Dig) (tag : MTag)
    (V : IncV) (roots : EndpointSlotRoots) (openings : OwnedEndpoints.LocalOpenings)
    (D : (ch : List Fp2) → (s : ℕ) → Fp2 →
      ZK60.HonestClassify.SlotData (atLog (V.bp (incCtx V.pub ch)) (incElog V.pub V.geo.bLogN s)))
    (epRoot : Dig) (token : Dig → List Block.ZClaim → Tr → Except String Block.OpeningZk)
    (before after : WireRun.RunState Source) (frame : JRunInterface.Frame)
    (hgt : (InWire.jInStageGeom V).g.slots.length = (InWire.jInStageGeom V).g.terms.length)
    (hdom : (InWire.jInStageGeom V).g.maskDom ≤ 2 ^ 64)
    (henc : (InWire.jInStageGeom V).g.blk.encCols ≤ 2 ^ 64)
    (hEmit : Bookends.emitJIn H stmtD tag (InWire.jInStageGeom V)
      (OwnedEndpoints.inc H V roots openings D epRoot token) before = .ok (after, frame))
    (hSegProps : ∀ seg pairs c ending,
      OwnedEndpoints.inc H V roots openings D epRoot token
        ⟨before.cursor, jBindRootC H stmtD before.binding before.owner.sourceSeal.root before.transcript,
          before.binding, some before.owner.sourceSeal.root, before.joint, before.owner⟩ = .ok (seg, pairs, c, ending) →
      ReadbackEndpoints.EndPaths V.blk.path seg ∧
      pathsDepth "input token endpoint" V.ed.path 0 (seg.closes.headD IncV.ozk0).columns = .ok () ∧
      CoreCanon seg.core ∧ CoreShape (InWire.jInStageGeom V).g seg.core ∧
      List.Forall₂ CloseOk (InWire.jInStageGeom V).closes seg.closes ∧
      InWire.FirstColRoot H tag (InWire.jInStageGeom V).g.maskPath seg.core.maskOpen.columns seg.core.maskRoot ∧
      InWire.FirstColRoot H tag (InWire.jInStageGeom V).g.blk.path seg.core.aOpen.columns seg.core.aRoot ∧
      InWire.FirstColRoot H tag (InWire.jInStageGeom V).g.blk.path seg.core.hOpen.columns seg.core.hRoot ∧
      (∀ d k r oT, (InWire.jInStageGeom V).closes = [(d, k, r)] → seg.closes = [oT] →
        InWire.FirstColRoot H tag d.path oT.columns epRoot)) :
    ∃ seg rows,
      InWire.decodeInstalledJIn H tag (InWire.jInStageGeom V) epRoot before.binding
        (posTag H before.transcript) frame = .ok (seg, before.owner.sourceSeal.root, posTag H after.transcript) ∧
      jIncVerify H V epRoot seg
        (jBindRootC H stmtD before.binding before.owner.sourceSeal.root before.transcript) =
        .ok ((rows, []), after.transcript) ∧
      pushAll before.joint.census .inC rows = some after.joint.census := by
  unfold Bookends.emitJIn at hEmit
  simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at hEmit
  obtain ⟨opened, hEnter, ⟨seg, pairs, claims, ending⟩, hInc, raw, hEnc, hOk⟩ := hEmit
  obtain ⟨hStart, hRoot, hTr, hBind, hOwn, hJoint⟩ := Bookends.enterJIn_cuts H stmtD before opened hEnter
  have hState : opened.state =
      ⟨before.cursor, jBindRootC H stmtD before.binding before.owner.sourceSeal.root before.transcript,
        before.binding, some before.owner.sourceSeal.root, before.joint, before.owner⟩ := by
    cases hs : opened.state
    · simp only [hs] at hRoot hTr hBind hOwn hJoint
      have hCur : opened.state.cursor = before.cursor := by
        unfold Bookends.enterJIn at hEnter
        split at hEnter
        · cases hEnter; rfl
        · cases hEnter
      simp only [hs] at hCur
      subst hCur hTr hBind hRoot hJoint hOwn
      rfl
  rw [hState] at hInc
  obtain ⟨hPath, hTok, hCan, hSh, hCl, hM0, hA0, hH0, hT0⟩ := hSegProps seg pairs claims ending hInc
  obtain ⟨_, rows, hVer, hPush⟩ :=
    ReadbackEndpoints.writtenInc_replay H V roots openings D epRoot token _ seg pairs claims ending hPath hTok hInc
  have hPair : after = ⟨JRunInterface.Cursor.inC.next, ending, opened.state.binding, opened.state.root,
      ⟨pairs.next, claims⟩, ⟨opened.state.owner.sourceSeal, pairs⟩⟩ ∧ frame = raw := by
    have h1 := Except.ok.inj hOk
    exact ⟨congrArg Prod.fst h1.symm, congrArg Prod.snd h1.symm⟩
  obtain ⟨rfl, rfl⟩ := hPair
  have hDec := InWire.decodeInstalledJIn_of_encode H tag (InWire.jInStageGeom V) seg
    epRoot opened.state.owner.sourceSeal.root opened.state.binding opened.wireStart (posTag H ending) frame
    hgt hdom henc hCan hSh hCl hM0 hA0 hH0 hT0 hEnc
  rw [hOwn, hBind, hStart] at hDec
  exact ⟨seg, rows, hDec, hVer, hPush⟩

/-- A successful `Bookends.emitJOut` backed by `OwnedEndpoints.outc` and `InstalledProducer.attachVerified`
simultaneously satisfies the independent OUT-C wire decoder (`decodeJointOutBytes`) AND `jOutcVerify`
+ `pushAll` + `finishCensusProjection` + `evalClaims` + `jointVerifyX`. -/
theorem emitJOut_readback {Ω Source SrcC FP : Type}
    (A : InstalledProducer.WitnessAlgorithms Ω Source SrcC FP)
    (H : HIn → Dig) (tag : MTag) (tags : Role → MTag) (key : Dig) (nttLog : ℕ)
    (ω : Ω) (g : StageGeom) (J : JointGeo)
    (V : OutcV) (roots : EndpointSlotRoots) (openings : OwnedEndpoints.LocalOpenings)
    (D : (s : ℕ) → Fp2 → ZK60.HonestClassify.SlotData (atLog V.bp V.bp.endpointLogN))
    (before : WireRun.RunState Source) (out : Bookends.FinalOut Source (List ZK60.B6b.TowerExec.SiteJ))
    (hgt : g.g.slots.length = g.g.terms.length)
    (hdom : g.g.maskDom ≤ 2 ^ 64) (henc : g.g.blk.encCols ≤ 2 ^ 64)
    (hEmit : Bookends.emitJOut H tag g J WideExec.projectWide
      (InstalledProducer.attachVerified A H tags key nttLog ω)
      (OwnedEndpoints.outc H V roots openings D) before = .ok out)
    (hJointDec : ∃ first tail, decodeJoint J out.finished.proof = some (first, tail))
    (hSegProps : ∀ seg pairs c ending,
      OwnedEndpoints.outc H V roots openings D before = .ok (seg, pairs, c, ending) →
      ReadbackEndpoints.EndPaths V.blk.path seg ∧
      CoreCanon seg.core ∧ CoreShape g.g seg.core ∧
      InWire.FirstColRoot H tag g.g.maskPath seg.core.maskOpen.columns seg.core.maskRoot ∧
      InWire.FirstColRoot H tag g.g.blk.path seg.core.aOpen.columns seg.core.aRoot ∧
      InWire.FirstColRoot H tag g.g.blk.path seg.core.hOpen.columns seg.core.hRoot) :
    ∃ seg rows,
      OutWire.decodeJointOutBytes g J (RetainedFrontier.expandOut H tag g)
        out.frame before.binding (posTag H before.transcript) =
        some (seg, out.finished.proof, posTag H out.state.transcript) ∧
      jOutcVerify H V seg before.transcript = .ok ((rows, []), out.finished.afterEndpoint) ∧
      pushAll before.joint.census .outC rows = some out.finished.census ∧
      jointVerifyX H tags (InstalledProducer.attachmentCfg key nttLog)
        out.finished.afterEndpoint (A.sourceRoot before.owner.sourceSeal.source)
        out.finished.wide out.finished.proof = some out.state.transcript := by
  obtain ⟨seg, pairs, claims, ending, hOutc, hWrite⟩ :=
    Bookends.emitJOut_local H tag g J WideExec.projectWide
      (InstalledProducer.attachVerified A H tags key nttLog ω)
      (OwnedEndpoints.outc H V roots openings D) before out hEmit
  obtain ⟨_, hFin, hEnc, _, _, hEndTr, _, _⟩ :=
    Bookends.writeJOutFrame_cuts H tag g J WideExec.projectWide
      (InstalledProducer.attachVerified A H tags key nttLog ω) before seg pairs claims ending out hWrite
  obtain ⟨hCenFin, _, hAfterEp, hAttach⟩ :=
    Bookends.finishJoint_trace WideExec.projectWide
      (InstalledProducer.attachVerified A H tags key nttLog ω)
      before.owner.sourceSeal.source pairs claims ending out.finished hFin
  obtain ⟨hPath, hCan, hSh, hM0, hA0, hH0⟩ := hSegProps seg pairs claims ending hOutc
  obtain ⟨rows, hVer, hPush⟩ :=
    ReadbackEndpoints.writtenOutc_replay H V roots openings D before seg pairs claims ending hPath hOutc
  obtain ⟨first, tail, hJDec⟩ := hJointDec
  have hDec := decodeJointOutBytes_of_encode H tag g J seg out.finished.proof
    before.binding (posTag H before.transcript) (posTag H out.finished.afterTower) out.frame
    first tail hgt hdom henc hCan hSh hJDec hM0 hA0 hH0 hEnc
  have hCenEq : out.finished.census = claims := by
    unfold finishCensusProjection censusFinish at hCenFin
    split at hCenFin
    · split at hCenFin
      · exact (Option.some.inj hCenFin).symm
      · simp at hCenFin
    · simp at hCenFin
  have hJVer : jointVerifyX H tags (InstalledProducer.attachmentCfg key nttLog)
      out.finished.afterEndpoint (A.sourceRoot before.owner.sourceSeal.source)
      out.finished.wide out.finished.proof = some out.finished.afterTower := by
    unfold InstalledProducer.attachVerified at hAttach
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hAttach
    obtain ⟨bytes, _, ended, hJv, hEq⟩ := hAttach
    obtain ⟨rfl, rfl⟩ := hEq
    rw [hAfterEp]
    exact hJv
  refine ⟨seg, rows, ?_, ?_, ?_, ?_⟩
  · rw [hEndTr]; exact hDec
  · rw [hAfterEp]; exact hVer
  · rw [hCenEq]; exact hPush
  · rw [hEndTr]; exact hJVer

/-! ## 3. Installed-Shape `huw` Proofs for `ProverCommit` (Discharges J10 Note 4) -/

/-- Every shape of the installed Shield 3B joint tower (`OutWire.shield3bOutJointGeo`)
satisfies `ProverCommit.commitRowsWith_total` / `commit_after_switch`'s `huw` premise
(`s.role ∈ [.h, .joint, .w2, .w3] → s.maskWords ≤ s.width`). -/
theorem shield3bOutJointGeo_huw :
    let J := OutWire.shield3bOutJointGeo
    (J.src.role ∈ [Role.h, .joint, .w2, .w3] → J.src.maskWords ≤ J.src.width) ∧
    (J.later.w2.role ∈ [Role.h, .joint, .w2, .w3] → J.later.w2.maskWords ≤ J.later.w2.width) ∧
    (J.later.w3.role ∈ [Role.h, .joint, .w2, .w3] → J.later.w3.maskWords ≤ J.later.w3.width) ∧
    (J.later.w4.role ∈ [Role.h, .joint, .w2, .w3] → J.later.w4.maskWords ≤ J.later.w4.width) := by
  refine ⟨fun _ => by decide, fun _ => by decide, fun _ => by decide, fun h => by simp [OutWire.shield3bOutJointGeo] at h⟩

/-- Any layout-checked Shield 3B joint-tower `W2`, `W3`, or `W4` switch commits totally
via `ProverCommit.commit_after_switch` with zero remaining `huw` obligation. -/
theorem commit_after_switch_shield3bJoint_w2 (H : HIn → Dig) (tags : Role → MTag)
    (st : ProverFold.RoundState) (u : List Fp2) (coins : ProverCommit.SwitchCoins)
    (src : ProverCommit.SourceRows)
    (h : ProverCommit.switchPack OutWire.shield3bOutJointGeo.src OutWire.shield3bOutJointGeo.later.w2
      st u coins = some src) :
    ∃ o, ProverCommit.commitRows H tags OutWire.shield3bOutJointGeo.later.w2 src coins.salts = some o ∧
      o.shape = OutWire.shield3bOutJointGeo.later.w2 ∧ o.salts = coins.salts :=
  ProverCommit.commit_after_switch H tags _ _ st u coins src h shield3bOutJointGeo_huw.2.1

theorem commit_after_switch_shield3bJoint_w3 (H : HIn → Dig) (tags : Role → MTag)
    (st : ProverFold.RoundState) (u : List Fp2) (coins : ProverCommit.SwitchCoins)
    (src : ProverCommit.SourceRows)
    (h : ProverCommit.switchPack OutWire.shield3bOutJointGeo.later.w2 OutWire.shield3bOutJointGeo.later.w3
      st u coins = some src) :
    ∃ o, ProverCommit.commitRows H tags OutWire.shield3bOutJointGeo.later.w3 src coins.salts = some o ∧
      o.shape = OutWire.shield3bOutJointGeo.later.w3 ∧ o.salts = coins.salts :=
  ProverCommit.commit_after_switch H tags _ _ st u coins src h shield3bOutJointGeo_huw.2.2.1

theorem commit_after_switch_shield3bJoint_w4 (H : HIn → Dig) (tags : Role → MTag)
    (st : ProverFold.RoundState) (u : List Fp2) (coins : ProverCommit.SwitchCoins)
    (src : ProverCommit.SourceRows)
    (h : ProverCommit.switchPack OutWire.shield3bOutJointGeo.later.w3 OutWire.shield3bOutJointGeo.later.w4
      st u coins = some src) :
    ∃ o, ProverCommit.commitRows H tags OutWire.shield3bOutJointGeo.later.w4 src coins.salts = some o ∧
      o.shape = OutWire.shield3bOutJointGeo.later.w4 ∧ o.salts = coins.salts :=
  ProverCommit.commit_after_switch H tags _ _ st u coins src h shield3bOutJointGeo_huw.2.2.2

/-! ## 4. Non-Vacuity & Negative Controls -/

/-- Negative control: a narrow `w2` shape (`rows = 16` → `rowVars = 4` → `maskWords = 9`,
`width = 4`) violates `ProverCommit`'s `huw` bound (`maskWords ≤ width`), showing the
installed-shape check is load-bearing. -/
private def badW2Shape : Shp := ⟨.w2, 16, 4, 4, 4, 4⟩

theorem badW2Shape_violates_huw : ¬ (badW2Shape.maskWords ≤ badW2Shape.width) := by decide

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Bool
  premises ok := ok = true
  honestAccepts ok :=
    (if ok then
      OutWire.shield3bOutJointGeo.src.maskWords ≤ OutWire.shield3bOutJointGeo.src.width ∧
      OutWire.shield3bOutJointGeo.later.w2.maskWords ≤ OutWire.shield3bOutJointGeo.later.w2.width ∧
      OutWire.shield3bOutJointGeo.later.w3.maskWords ≤ OutWire.shield3bOutJointGeo.later.w3.width ∧
      ¬ (badW2Shape.maskWords ≤ badW2Shape.width)
     else
      badW2Shape.maskWords ≤ badW2Shape.width)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨true, rfl, ⟨by decide, by decide, by decide, badW2Shape_violates_huw⟩⟩

end ZK60.Lib.SegmentRun.JHonest.EndpointWireReadback
