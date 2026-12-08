/-
Order b1 (b) of the J8 lane record (FINDING 12 ruling (a)), OUT-C: **the OUT-C wire round trip at any leaf rule.**

The twins of `EndpointWireReadback.decodeJointOut_of_encode` / `decodeJointOutBytes_of_encode` at the leaf-rule
retained writer and reader (`LeafRuleProver.packOutR lr` / `expandOutR lr`, the OUT-C reader of `runStepsR lr`). Each
statement and proof is its original's with the retained group round trip replaced by `FrontierRJ.packOutR_restores`
and `FirstColRoot` by `InWireRJ.FirstColRootR`; the leaf-free private helpers of `EndpointWireReadback` are used as
they are.

* **`decodeJointOutR_of_encode`**, `decodeJointOutBytesR_of_encode`: every accepted OUT-C frame written with
  `packOutR lr` decodes back with `expandOutR lr` to its segment, its attached joint tower bytes and its end tag.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the OUT-C writer refuses a segment carrying a `B` root whatever the
leaf rule (the frame check `decodeJointOutR_of_encode` consumes); failure control: the installed OUT-C wire geometry
flag passes on the small fixture geometry.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.FrontierRJ
import ZK60Formal.Lib.SegmentRun.JHonest.InWireRJ
import ZK60Formal.Lib.SegmentRun.JHonest.EndpointWireReadback

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.DecodeOutRJ

open ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.B6b.TowerExec (Role Shp JointGeo jointWireLen decodeJoint jointVerifyX)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (packOutR expandOutR)
open ZK60.Lib.SegmentRun.JHonest.InWireRJ (FirstColRootR)
open ZK60.Lib.SegmentRun.JHonest.FrontierRJ (packOutR_restores)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open private testStage testSegment testRoot from ZK60Formal.Lib.SegmentRun.JHonest.OutWire
open private jTake_append flatMap_const_len_ep encFp2s_len_ep encCol_len_ep encSlots_len_ep rdJHeader_out_enc from
  ZK60Formal.Lib.SegmentRun.JHonest.EndpointWireReadback

/-- **Parametric OUT-C wire roundtrip**: for any hash `H`, tags `tag`, stage geometry `g`,
joint tower geometry `J`, canonical shaped segment `s` whose three opening groups' first
columns authenticate to `s.core.maskRoot`, `s.core.aRoot`, `s.core.hRoot`, and any attached
joint tower bytes decoding under `decodeJoint J`, every accepted `encodeInstalledJOut` frame
decodes back via `decodeJointOut` to `(s, ⟨jointBytes, first, tail⟩, endTag)`. -/
theorem decodeJointOutR_of_encode (lr : LeafRule) (H : HIn → Dig) (tag : MTag) (g : StageGeom) (J : JointGeo)
    (s : StageSeg) (jointBytes : List UInt8) (binding start endTag : Dig) (wire : List UInt8)
    (first : ZK60.B6b.TowerExec.LaterP) (tail : ZK60.B6b.TowerExec.LaterTail)
    (hgt : g.g.slots.length = g.g.terms.length)
    (hdom : g.g.maskDom ≤ 2 ^ 64) (henc : g.g.blk.encCols ≤ 2 ^ 64)
    (hcan : CoreCanon s.core) (hsh : CoreShape g.g s.core)
    (hJoint : decodeJoint J jointBytes = some (first, tail))
    (hM0 : FirstColRootR lr H tag g.g.maskPath s.core.maskOpen.columns s.core.maskRoot)
    (hA0 : FirstColRootR lr H tag g.g.blk.path s.core.aOpen.columns s.core.aRoot)
    (hH0 : FirstColRootR lr H tag g.g.blk.path s.core.hOpen.columns s.core.hRoot)
    (h : OutWire.encodeInstalledJOut g J (packOutR lr H tag g) s jointBytes binding start endTag = .ok wire) :
    OutWire.decodeJointOut g J (expandOutR lr H tag g) binding start wire =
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
            have hReadM := packOutR_restores lr H tag g 0 _ rfl _ _ cm cm0 s.core.maskRoot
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
            have hReadA := packOutR_restores lr H tag g 1 _ rfl _ _ ca ca0 s.core.aRoot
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
            have hReadH := packOutR_restores lr H tag g 2 _ rfl _ _ ch ch0 s.core.hRoot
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
            have hDecOpens : jDecOpens (OutWire.jOutRetainedRead g (expandOutR lr H tag g)) 0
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
            refine OutWire.decodeJointOut_of_eq g J (expandOutR lr H tag g) binding start _ s
              jointBytes first tail endTag hJoint ?_
            unfold OutWire.decodeJOutEndpoint
            rw [hWireForm] at hWireLim ⊢
            simp only [hgeom, Bool.true_eq_false, ↓reduceIte, hWireLim, hHeadRd,
              jTake_append bodyBytes _ hBodyLen, hTakeA', hTakeH', hTakeM', hDecOpens,
              jTake_append jointBytes _ hJLen, hTakeEnd, ne_eq, not_true_eq_false,
              hRebuilt, hDecStage, Bind.bind, Except.bind]

/-- `RunSteps.decodeOut` adapter corollary of `decodeJointOut_of_encode`. -/
theorem decodeJointOutBytesR_of_encode (lr : LeafRule) (H : HIn → Dig) (tag : MTag) (g : StageGeom) (J : JointGeo)
    (s : StageSeg) (jointBytes : List UInt8) (binding start endTag : Dig) (wire : List UInt8)
    (first : ZK60.B6b.TowerExec.LaterP) (tail : ZK60.B6b.TowerExec.LaterTail)
    (hgt : g.g.slots.length = g.g.terms.length)
    (hdom : g.g.maskDom ≤ 2 ^ 64) (henc : g.g.blk.encCols ≤ 2 ^ 64)
    (hcan : CoreCanon s.core) (hsh : CoreShape g.g s.core)
    (hJoint : decodeJoint J jointBytes = some (first, tail))
    (hM0 : FirstColRootR lr H tag g.g.maskPath s.core.maskOpen.columns s.core.maskRoot)
    (hA0 : FirstColRootR lr H tag g.g.blk.path s.core.aOpen.columns s.core.aRoot)
    (hH0 : FirstColRootR lr H tag g.g.blk.path s.core.hOpen.columns s.core.hRoot)
    (h : OutWire.encodeInstalledJOut g J (packOutR lr H tag g) s jointBytes binding start endTag = .ok wire) :
    OutWire.decodeJointOutBytes g J (expandOutR lr H tag g) wire binding start =
      some (s, jointBytes, endTag) := by
  unfold OutWire.decodeJointOutBytes
  rw [decodeJointOutR_of_encode lr H tag g J s jointBytes binding start endTag wire first tail
    hgt hdom henc hcan hsh hJoint hM0 hA0 hH0 h]

/-! ## Non-vacuity -/

/-- `OutWire`'s small OUT-C test segment with a `B` root attached. -/
def fxSegB : StageSeg := { testSegment with bRoot := some (testRoot 1) }

/-- Non-vacuity. Fixture: a segment; premise: it is `OutWire`'s test segment with a `B` root; conclusion: the test
geometry passes the OUT-C wire flag check, and the leaf-rule OUT-C writer refuses the segment at that geometry whatever
the leaf rule, joint geometry, attachment and keys (failure control for the frame shape `decodeJointOutR_of_encode`
consumes). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := StageSeg
  premises s := s = fxSegB
  honestAccepts s := OutWire.jOutWireGeomOk testStage = true
    ∧ ∀ (lr : LeafRule) (H : HIn → Dig) (tag : MTag) (J : JointGeo) (jb : List UInt8) (binding start endTag : Dig),
      OutWire.encodeInstalledJOut testStage J (packOutR lr H tag testStage) s jb binding start endTag
        = .error "unexpected OUT-C boundary root or close"

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  have hg : OutWire.jOutWireGeomOk testStage = true := by decide
  refine ⟨fxSegB, rfl, hg, fun lr H tag J jb binding start endTag => ?_⟩
  unfold OutWire.encodeInstalledJOut
  simp [hg, fxSegB]

end ZK60.Lib.SegmentRun.JHonest.DecodeOutRJ
