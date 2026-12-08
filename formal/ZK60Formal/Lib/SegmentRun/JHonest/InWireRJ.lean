/-
Order b1 (b) of the J8 lane record (FINDING 12 ruling (a)), IN-C: **the IN-C wire round trip at any leaf rule.**

The twin of `InWire.decodeInstalledJIn_of_encode` at the leaf-rule IN-C writer and reader
(`LeafRuleRun.encodeInstalledJInR lr` / `decodeInstalledJInR lr`, whose retained groups go through
`LeafRuleProver.packR lr` / `expandR lr`). Each statement and proof is its `InWire` original's with the leaf replaced
by `LeafRuleExec.colLeafR lr`; the leaf-free private helpers of `InWire` are used as they are, and the retained
writer's round trip and byte bound are the tower lane's leaf-generic `TowerPackR2.expandR_of_packR` /
`pack_within_native_extentR`.

* `restoreEnc_genR`, `groupPackR_restores`: one retained group restores its ordinary bytes;
* `FirstColRootR`: an opening's first column authenticates to a root under the leaf rule;
* **`decodeInstalledJInR_of_encode`**: every accepted leaf-rule IN-C frame decodes back to its segment, its bound
  root and its end tag.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the toy oracle, a one-column opening whose root is its column's v2
leaf meets `FirstColRootR lrV2` at depth `0`; failure control: not at the root `toyDig 0`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.TowerPackR2
import ZK60Formal.Lib.SegmentRun.JPrivacy.LeafRuleRun

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.InWireRJ

open ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J
open ZK60.J.Run (jTake decodeJointIn)
open ZK60.Lib.SegmentRun.JHonest.InWire
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontier (Columns)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2 colLeafR toyH toyDig)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (expandR packR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (groupReadR groupPackR writeGroupsR encodeInstalledJInR
  decodeInstalledJInR)
open ZK60.Lib.SegmentRun.JHonest.TowerPackR2 (expandR_of_packR pack_within_native_extentR)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open private takeAppend jOutColumnsLimit_val rdU32_leBytes_in flatMap_const_len encFp2s_len_in encCol_len_in
  encSlots_len_aux rdJHeader_in_enc from ZK60Formal.Lib.SegmentRun.JHonest.InWire

theorem restoreEnc_genR (lr : LeafRule) (H : HIn → Dig) (tag : MTag) (g : StageGeom) (i : ℕ)
    (d : Group) (cap : ℕ) (root : Dig) (clear packed rest : List UInt8)
    (hd : groupAt g i = some d) (hc : groupBound d = .ok cap)
    (hclr : clear.length = d.clear) (hcap : packed.length ≤ cap) (hU32 : packed.length < 2 ^ 32) :
    groupReadR lr H tag g i root.toList (clear ++ (leBytes 4 packed.length ++ (packed ++ rest))) =
      (expandR lr H tag d.columns root packed).map (fun ws => (clear ++ ws, rest)) := by
  unfold groupReadR
  simp only [hd, digOf?_toList, Bind.bind, Except.bind, ZK60.J.Blk.rdRestore, hc]
  rw [Block.Rd.bnd_of_ok (rdBytes_enc _ _ _ hclr), Block.Rd.bnd_of_ok (rdU32_leBytes_in _ hU32 _),
    Block.Rd.bnd_of_ok (Block.Rd.guard_enc (c := cap < packed.length) _ (Nat.not_lt.mpr hcap)),
    Block.Rd.bnd_of_ok (rdBytes_enc _ _ _ rfl)]
  cases expandR lr H tag d.columns root packed <;> rfl

theorem groupPackR_restores (lr : LeafRule) (H : HIn → Dig) (tag : MTag) (g : StageGeom) (i : ℕ)
    (d : Group) (hd : groupAt g i = some d)
    (clearBytes restCols compact : List UInt8) (c : Column) (root : Dig)
    (hclr : clearBytes.length = d.clear) (hcan : ColCanon c)
    (hj : c.j < 2 ^ d.columns.depth) (hrows : c.col.length = d.columns.rows)
    (hpath : c.path.length = d.columns.depth)
    (hroot : foldPath H tag (colLeafR lr H tag c.col c.salt) c.j c.path = root)
    (hp : groupPackR lr H tag d (clearBytes ++ (encColumn c ++ restCols)) = .ok compact) :
    ∀ suffix, groupReadR lr H tag g i root.toList (compact ++ suffix) =
      .ok (clearBytes ++ (encColumn c ++ restCols), suffix) := by
  intro suffix
  unfold groupPackR at hp
  simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at hp
  obtain ⟨extent, hext, ⟨clr, native⟩, htake, hp⟩ := hp
  have htake' := takeAppend clearBytes (encColumn c ++ restCols) hclr
  rw [htake'] at htake
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj htake)
  split at hp
  · cases hp
  · simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at hp
    obtain ⟨⟨first, rem⟩, hcol, packed, hpack, hp⟩ := hp
    split at hp
    · cases hp
    · rename_i h32
      have hcompact : compact = clearBytes ++ leBytes 4 packed.length ++ packed := by
        simpa [pure, Except.pure] using (Except.ok.inj hp).symm
      have hd64 := (jOutColumnsLimit_val d.columns.count d.columns.rows d.columns.depth extent hext).2
      have hcol' := Block.rdColumn_enc d.columns.rows (2 ^ d.columns.depth) d.columns.depth c
        hcan hj hd64 hrows hpath restCols
      rw [hcol'] at hcol
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hcol)
      rw [hroot] at hpack
      have hcap := pack_within_native_extentR lr H tag d.columns root
        (encColumn c ++ restCols) packed extent hext hpack
      have hexp := expandR_of_packR lr H tag d.columns root
        (encColumn c ++ restCols) packed hpack
      have hlt32 : packed.length < 2 ^ 32 := Nat.lt_of_not_ge h32
      rw [hcompact]
      simp only [List.append_assoc]
      rw [restoreEnc_genR lr H tag g i d extent root clearBytes packed suffix hd hext hclr hcap hlt32, hexp]
      rfl


/-- First column of an opening authenticates its Merkle path to `root` and lies within `2 ^ depth`. -/
def FirstColRootR (lr : LeafRule) (H : HIn → Dig) (tag : MTag) (depth : ℕ) (cols : List Column) (root : Dig) : Prop :=
  ∃ c cs, cols = c :: cs ∧ c.j < 2 ^ depth ∧
    foldPath H tag (colLeafR lr H tag c.col c.salt) c.j c.path = root

/-- **Parametric IN-C wire roundtrip**: for any hash `H`, tags `tag`, stage geometry `g`,
canonical shaped segment `s` whose four opening groups' first columns authenticate to
`s.core.maskRoot`, `s.core.aRoot`, `s.core.hRoot`, and the statement's `incoming` token root
(kept distinct from the bound J `root`), every accepted `encodeInstalledJIn` frame decodes back
via `decodeInstalledJIn` to `(s, root, endTag)`. -/
theorem decodeInstalledJInR_of_encode (lr : LeafRule) (H : HIn → Dig) (tag : MTag) (g : StageGeom) (s : StageSeg)
    (incoming root binding start endTag : Dig) (wire : List UInt8)
    (hgt : g.g.slots.length = g.g.terms.length)
    (hdom : g.g.maskDom ≤ 2 ^ 64) (henc : g.g.blk.encCols ≤ 2 ^ 64)
    (hcan : CoreCanon s.core) (hsh : CoreShape g.g s.core)
    (hcl : List.Forall₂ CloseOk g.closes s.closes)
    (hM0 : FirstColRootR lr H tag g.g.maskPath s.core.maskOpen.columns s.core.maskRoot)
    (hA0 : FirstColRootR lr H tag g.g.blk.path s.core.aOpen.columns s.core.aRoot)
    (hH0 : FirstColRootR lr H tag g.g.blk.path s.core.hOpen.columns s.core.hRoot)
    (hT0 : ∀ d k r oT, g.closes = [(d, k, r)] → s.closes = [oT] →
      FirstColRootR lr H tag d.path oT.columns incoming)
    (h : encodeInstalledJInR lr H tag g s root binding start endTag = .ok wire) :
    decodeInstalledJInR lr H tag g incoming binding start wire = .ok (s, root, endTag) := by
  unfold encodeInstalledJInR at h
  split at h
  · cases h
  · rename_i hgeomNot
    have hgeom : jInWireGeomOk g = true := by simpa using hgeomNot
    simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at h
    obtain ⟨_, hVal, h⟩ := h
    split at h
    · cases h
    · rename_i hPlainLenNot
      have hPlainLen : (encStage g binding start s endTag).length = g.len := by simpa using hPlainLenNot
      simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at h
      obtain ⟨⟨header, afterHeader⟩, hTakeH, ⟨body, afterBody⟩, hTakeB, ⟨packed, afterPacked⟩, hWrite,
        ⟨trailer, ending⟩, hTakeT, h⟩ := h
      split at h
      · cases h
      · rename_i hFinNot
        have hFinParts : ending = [] ∧ (inEnvelope header body packed trailer root).length ≤ jInWireLimit g := by
          simpa [Bool.or_eq_true] using hFinNot
        have hWireLim : ¬ jInWireLimit g < (inEnvelope header body packed trailer root).length :=
          Nat.not_lt.mpr hFinParts.2
        have hWireEq : wire = inEnvelope header body packed trailer root := by
          simpa [pure, Except.pure] using (Except.ok.inj h).symm
        subst hWireEq
        have hgeomParts : g.total = segments ∧ g.index = 0 ∧ g.magic = ZK60.J.Blk.jMagic ∧
            g.hasB = false ∧ g.closes.length = 1 := by
          simpa [jInWireGeomOk] using hgeom
        obtain ⟨hTot, hIdx, hMag, hHasB, hClLen⟩ := hgeomParts
        obtain ⟨hsl, hslot, hmq, hmp, hmc, hmcol, hah, haG, hhG, haR, hhR⟩ := hsh
        cases hClEq : g.closes with
        | nil => simp [hClEq] at hClLen
        | cons clSpec clRest =>
          cases clRest with
          | cons _ _ => simp [hClEq] at hClLen
          | nil =>
            rcases clSpec with ⟨dT, kT, rT⟩
            rw [hClEq] at hcl
            cases hSClEq : s.closes with
            | nil => rw [hSClEq] at hcl; cases hcl
            | cons oT sClRest =>
              cases sClRest with
              | cons _ _ =>
                rw [hSClEq] at hcl
                cases (List.forall₂_cons.mp hcl).2
              | nil =>
                have hclT : CloseOk (dT, kT, rT) oT := by
                  rw [hSClEq] at hcl
                  exact (List.forall₂_cons.mp hcl).1
                have hBNone : s.bRoot = none := by
                  cases hbr : s.bRoot with
                  | none => rfl
                  | some b =>
                    unfold validateStageWireShape at hVal
                    dsimp only at hVal
                    split_ifs at hVal with h1 h2 h3
                    simp [hbr, hHasB] at h3
                -- Decompose encStage g binding start s endTag
                let headBytes := g.magic ++ (binding.toList ++ (le64 (UInt64.ofNat g.total) ++
                  (le64 (UInt64.ofNat g.index) ++ start.toList)))
                let bodyBytes := s.core.aRoot.toList ++ (s.core.hRoot.toList ++
                  (s.core.maskRoot.toList ++ s.core.slots.flatMap encSlot))
                let plainM := encMask s.core.maskOpen
                let plainA := encHiding s.core.aOpen
                let plainH := encHiding s.core.hOpen
                let plainT := encHiding oT
                have hStageEq : encStage g binding start s endTag =
                    headBytes ++ (bodyBytes ++ (plainM ++ (plainA ++ (plainH ++ (plainT ++ endTag.toList))))) := by
                  simp [encStage, encCore, headBytes, bodyBytes, plainM, plainA, plainH, plainT,
                    hBNone, encOpt, hSClEq, List.append_assoc]
                have hHeadLen : headBytes.length = ZK60.J.Blk.runHeader := by
                  simp only [headBytes, List.length_append, hMag, le64_length, ZK60.J.Blk.runHeader]
                  have hb : binding.toList.length = 32 := binding.2
                  have hs : start.toList.length = 32 := start.2
                  have hm : ZK60.J.Blk.jMagic.length = 8 := rfl
                  omega
                have hSlotsLen : (s.core.slots.flatMap encSlot).length = g.g.slotsLen := by
                  exact encSlots_len_aux s.core.slots g.g.slots g.g.terms hsl hgt hslot
                have hBodyLen : bodyBytes.length = jInWirePrefix g - ZK60.J.Blk.runHeader := by
                  simp only [bodyBytes, List.length_append, hSlotsLen, jInWirePrefix]
                  have ha : s.core.aRoot.toList.length = 32 := s.core.aRoot.2
                  have hh : s.core.hRoot.toList.length = 32 := s.core.hRoot.2
                  have hm : s.core.maskRoot.toList.length = 32 := s.core.maskRoot.2
                  omega
                rw [hStageEq] at hTakeH
                rw [takeAppend headBytes _ hHeadLen] at hTakeH
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hTakeH)
                rw [takeAppend bodyBytes _ hBodyLen] at hTakeB
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hTakeB)
                -- Unpack writeGroups [0, 1, 2, 3]
                unfold writeGroupsR at hWrite
                simp only [groupAt, ZK60.ProtocolClassify.ex_bind_ok_iff] at hWrite
                obtain ⟨_, h0d, e0, he0, ⟨p0, r0⟩, ht0, c0, hc0,
                  ⟨o1, tr1⟩, hWrite1, hW0⟩ := hWrite
                obtain rfl := Except.ok.inj h0d
                unfold writeGroupsR at hWrite1
                simp only [groupAt, ZK60.ProtocolClassify.ex_bind_ok_iff] at hWrite1
                obtain ⟨_, h1d, e1, he1, ⟨p1, r1⟩, ht1, c1, hc1,
                  ⟨o2, tr2⟩, hWrite2, hW1⟩ := hWrite1
                obtain rfl := Except.ok.inj h1d
                unfold writeGroupsR at hWrite2
                simp only [groupAt, ZK60.ProtocolClassify.ex_bind_ok_iff] at hWrite2
                obtain ⟨_, h2d, e2, he2, ⟨p2, r2⟩, ht2, c2, hc2,
                  ⟨o3, tr3⟩, hWrite3, hW2⟩ := hWrite2
                obtain rfl := Except.ok.inj h2d
                unfold writeGroupsR at hWrite3
                simp only [groupAt, hClEq, ZK60.ProtocolClassify.ex_bind_ok_iff] at hWrite3
                obtain ⟨_, h3d, e3, he3, ⟨p3, r3⟩, ht3, c3, hc3,
                  ⟨o4, tr4⟩, hWrite4, hW3⟩ := hWrite3
                obtain rfl := Except.ok.inj h3d
                have hW4 : o4 = [] ∧ tr4 = r3 := by
                  simpa [writeGroupsR] using (Except.ok.inj hWrite4).symm
                rcases hW4 with ⟨rfl, htr4⟩
                have hP3 : o3 = c3 ++ [] ∧ tr3 = r3 := by
                  simpa [pure, Except.pure, htr4] using (Except.ok.inj hW3).symm
                rcases hP3 with ⟨rfl, htr3⟩
                have hP2 : o2 = c2 ++ (c3 ++ []) ∧ tr2 = r3 := by
                  simpa [pure, Except.pure, htr3] using (Except.ok.inj hW2).symm
                rcases hP2 with ⟨rfl, htr2⟩
                have hP1 : o1 = c1 ++ (c2 ++ (c3 ++ [])) ∧ tr1 = r3 := by
                  simpa [pure, Except.pure, htr2] using (Except.ok.inj hW1).symm
                rcases hP1 with ⟨rfl, htr1⟩
                have hP0 : packed = c0 ++ (c1 ++ (c2 ++ (c3 ++ []))) ∧ afterPacked = r3 := by
                  simpa [pure, Except.pure, htr1] using (Except.ok.inj hW0).symm
                rcases hP0 with ⟨rfl, hap⟩
                rw [hap] at hTakeT
                -- Compute exact lengths of plainM, plainA, plainH, plainT
                have hMLen : plainM.length = 2 * g.g.maskVec * 16 + e0 := by
                  have hv0 := (jOutColumnsLimit_val _ _ _ _ he0).1
                  have hmc' : (s.core.maskOpen.columns.flatMap encColumn).length = e0 := by
                    rw [hv0, ← hmc]
                    exact flatMap_const_len encColumn _ s.core.maskOpen.columns (fun col hc =>
                      encCol_len_in col g.g.mRows g.g.maskPath (hmcol col hc).2.1 (hmcol col hc).2.2)
                  simp only [plainM, encMask, List.length_append, encFp2s_len_in, hmq, hmp, hmc']
                  omega
                have hALen : plainA.length = (g.g.aGroups + 1) * g.g.blk.vec * 16 + e1 := by
                  have hv1 := (jOutColumnsLimit_val _ _ _ _ he1).1
                  have haSh := hah s.core.aOpen (by simp)
                  have hgv : (s.core.aOpen.groupVecs.flatMap encFp2s).length = g.g.aGroups * (g.g.blk.vec * 16) := by
                    rw [← haG]
                    exact flatMap_const_len encFp2s (g.g.blk.vec * 16) s.core.aOpen.groupVecs
                      (fun v hv => by rw [encFp2s_len_in, haSh.2.1 v hv])
                  have hac : (s.core.aOpen.columns.flatMap encColumn).length = e1 := by
                    rw [hv1, ← haSh.2.2.1]
                    exact flatMap_const_len encColumn _ s.core.aOpen.columns (fun col hc =>
                      encCol_len_in col g.g.aRows g.g.blk.path (haR col hc) (haSh.2.2.2 col hc).2)
                  simp only [plainA, encHiding, List.length_append, hgv, encFp2s_len_in, haSh.1, hac]
                  ring
                have hHLen : plainH.length = (g.g.hGroups + 1) * g.g.blk.vec * 16 + e2 := by
                  have hv2 := (jOutColumnsLimit_val _ _ _ _ he2).1
                  have hhSh := hah s.core.hOpen (by simp)
                  have hgv : (s.core.hOpen.groupVecs.flatMap encFp2s).length = g.g.hGroups * (g.g.blk.vec * 16) := by
                    rw [← hhG]
                    exact flatMap_const_len encFp2s (g.g.blk.vec * 16) s.core.hOpen.groupVecs
                      (fun v hv => by rw [encFp2s_len_in, hhSh.2.1 v hv])
                  have hhc : (s.core.hOpen.columns.flatMap encColumn).length = e2 := by
                    rw [hv2, ← hhSh.2.2.1]
                    exact flatMap_const_len encColumn _ s.core.hOpen.columns (fun col hc =>
                      encCol_len_in col g.g.hRows g.g.blk.path (hhR col hc) (hhSh.2.2.2 col hc).2)
                  simp only [plainH, encHiding, List.length_append, hgv, encFp2s_len_in, hhSh.1, hhc]
                  ring
                have hTLen : plainT.length = (kT + 1) * dT.vec * 16 + e3 := by
                  have hv3 := (jOutColumnsLimit_val _ _ _ _ he3).1
                  have htSh : Block.HidingShape dT kT rT oT := hclT.2.1
                  have hgv : (oT.groupVecs.flatMap encFp2s).length = kT * (dT.vec * 16) := by
                    rw [← htSh.1]
                    exact flatMap_const_len encFp2s (dT.vec * 16) oT.groupVecs
                      (fun v hv => by rw [encFp2s_len_in, htSh.2.1 v hv])
                  have htc : (oT.columns.flatMap encColumn).length = e3 := by
                    rw [hv3, ← htSh.2.2.2.1]
                    exact flatMap_const_len encColumn _ oT.columns (fun col hc =>
                      encCol_len_in col rT dT.path (htSh.2.2.2.2 col hc).2.1 (htSh.2.2.2.2 col hc).2.2)
                  simp only [plainT, encHiding, List.length_append, hgv, encFp2s_len_in, htSh.2.2.1, htc]
                  ring
                rw [takeAppend plainM _ hMLen] at ht0
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ht0)
                rw [takeAppend plainA _ hALen] at ht1
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ht1)
                rw [takeAppend plainH _ hHLen] at ht2
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ht2)
                rw [takeAppend plainT _ hTLen] at ht3
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ht3)
                have hEndLen : endTag.toList.length = 32 := endTag.2
                have hTakeEnd := takeAppend endTag.toList [] hEndLen
                simp only [List.append_nil] at hTakeEnd
                rw [hTakeEnd] at hTakeT
                obtain ⟨rfl, _⟩ := Prod.mk.inj (Except.ok.inj hTakeT)
                -- Restore each of the 4 retained groups via groupPack_restores
                obtain ⟨cm, cms, hcmEq, hcmJ, hcmRoot⟩ := hM0
                have hMClr : (encFp2s s.core.maskOpen.q ++ encFp2s s.core.maskOpen.prox).length = 2 * g.g.maskVec * 16 := by
                  simp only [List.length_append, encFp2s_len_in, hmq, hmp]; omega
                have hMEq : plainM = (encFp2s s.core.maskOpen.q ++ encFp2s s.core.maskOpen.prox) ++
                    (encColumn cm ++ cms.flatMap encColumn) := by
                  simp [plainM, encMask, hcmEq, List.append_assoc]
                have hcmMem : cm ∈ s.core.maskOpen.columns := by rw [hcmEq]; exact List.mem_cons_self
                have hReadM := groupPackR_restores lr H tag g 0 _ rfl _ _ c0 cm s.core.maskRoot
                  hMClr (hcan.2.1.2.2 cm hcmMem) hcmJ
                  (hmcol cm hcmMem).2.1 (hmcol cm hcmMem).2.2 hcmRoot
                  (by rw [← hMEq]; exact hc0)
                obtain ⟨ca, cas, hcaEq, hcaJ, hcaRoot⟩ := hA0
                have haSh := hah s.core.aOpen (by simp)
                have hAClr : (s.core.aOpen.groupVecs.flatMap encFp2s ++ encFp2s s.core.aOpen.proxVec).length =
                    (g.g.aGroups + 1) * g.g.blk.vec * 16 := by
                  have hgv : (s.core.aOpen.groupVecs.flatMap encFp2s).length = g.g.aGroups * (g.g.blk.vec * 16) := by
                    rw [← haG]
                    exact flatMap_const_len encFp2s (g.g.blk.vec * 16) s.core.aOpen.groupVecs
                      (fun v hv => by rw [encFp2s_len_in, haSh.2.1 v hv])
                  simp only [List.length_append, hgv, encFp2s_len_in, haSh.1]; ring
                have hAEq : plainA = (s.core.aOpen.groupVecs.flatMap encFp2s ++ encFp2s s.core.aOpen.proxVec) ++
                    (encColumn ca ++ cas.flatMap encColumn) := by
                  simp [plainA, encHiding, hcaEq, List.append_assoc]
                have hcaMem : ca ∈ s.core.aOpen.columns := by rw [hcaEq]; exact List.mem_cons_self
                have hReadA := groupPackR_restores lr H tag g 1 _ rfl _ _ c1 ca s.core.aRoot
                  hAClr (hcan.2.2.1.2.2 ca hcaMem) hcaJ
                  (haR ca hcaMem) (haSh.2.2.2 ca hcaMem).2 hcaRoot
                  (by rw [← hAEq]; exact hc1)
                obtain ⟨ch, chs, hchEq, hchJ, hchRoot⟩ := hH0
                have hhSh := hah s.core.hOpen (by simp)
                have hHClr : (s.core.hOpen.groupVecs.flatMap encFp2s ++ encFp2s s.core.hOpen.proxVec).length =
                    (g.g.hGroups + 1) * g.g.blk.vec * 16 := by
                  have hgv : (s.core.hOpen.groupVecs.flatMap encFp2s).length = g.g.hGroups * (g.g.blk.vec * 16) := by
                    rw [← hhG]
                    exact flatMap_const_len encFp2s (g.g.blk.vec * 16) s.core.hOpen.groupVecs
                      (fun v hv => by rw [encFp2s_len_in, hhSh.2.1 v hv])
                  simp only [List.length_append, hgv, encFp2s_len_in, hhSh.1]; ring
                have hHEq : plainH = (s.core.hOpen.groupVecs.flatMap encFp2s ++ encFp2s s.core.hOpen.proxVec) ++
                    (encColumn ch ++ chs.flatMap encColumn) := by
                  simp [plainH, encHiding, hchEq, List.append_assoc]
                have hchMem : ch ∈ s.core.hOpen.columns := by rw [hchEq]; exact List.mem_cons_self
                have hReadH := groupPackR_restores lr H tag g 2 _ rfl _ _ c2 ch s.core.hRoot
                  hHClr (hcan.2.2.2.2.2 ch hchMem) hchJ
                  (hhR ch hchMem) (hhSh.2.2.2 ch hchMem).2 hchRoot
                  (by rw [← hHEq]; exact hc2)
                obtain ⟨ct, cts, hctEq, hctJ, hctRoot⟩ := hT0 dT kT rT oT hClEq hSClEq
                have htSh : Block.HidingShape dT kT rT oT := hclT.2.1
                have hTClr : (oT.groupVecs.flatMap encFp2s ++ encFp2s oT.proxVec).length =
                    (kT + 1) * dT.vec * 16 := by
                  have hgv : (oT.groupVecs.flatMap encFp2s).length = kT * (dT.vec * 16) := by
                    rw [← htSh.1]
                    exact flatMap_const_len encFp2s (dT.vec * 16) oT.groupVecs
                      (fun v hv => by rw [encFp2s_len_in, htSh.2.1 v hv])
                  simp only [List.length_append, hgv, encFp2s_len_in, htSh.2.2.1]; ring
                have hTEq : plainT = (oT.groupVecs.flatMap encFp2s ++ encFp2s oT.proxVec) ++
                    (encColumn ct ++ cts.flatMap encColumn) := by
                  simp [plainT, encHiding, hctEq, List.append_assoc]
                have hctMem : ct ∈ oT.columns := by rw [hctEq]; exact List.mem_cons_self
                have hReadT := groupPackR_restores lr H tag g 3
                  ⟨(kT + 1) * dT.vec * 16, ⟨dT.checks, rT, dT.path⟩⟩ (by simp [groupAt, hClEq]) _ _ c3 ct incoming
                  hTClr (hclT.1.2.2 ct hctMem) hctJ
                  (htSh.2.2.2.2 ct hctMem).2.1 (htSh.2.2.2.2 ct hctMem).2.2 hctRoot
                  (by rw [← hTEq]; exact hc3)
                -- Now run decodeInstalledJIn
                have hEnv : inEnvelope headBytes bodyBytes (c0 ++ (c1 ++ (c2 ++ (c3 ++ [])))) endTag.toList root =
                    headBytes ++ (root.toList ++ (bodyBytes ++ (c0 ++ (c1 ++ (c2 ++ (c3 ++ endTag.toList)))))) := by
                  simp [inEnvelope, List.append_assoc]
                have hHeadRd : ZK60.J.Blk.rdJHeader (blocks + 2) 0 binding start
                    (headBytes ++ (root.toList ++ (bodyBytes ++ (c0 ++ (c1 ++ (c2 ++ (c3 ++ endTag.toList))))))) =
                    .ok ((), root.toList ++ (bodyBytes ++ (c0 ++ (c1 ++ (c2 ++ (c3 ++ endTag.toList)))))) := by
                  have hHForm : headBytes = ZK60.J.Blk.jMagic ++ (binding.toList ++
                      (le64 (UInt64.ofNat segments) ++ (le64 (UInt64.ofNat 0) ++ start.toList))) := by
                    simp [headBytes, hMag, hTot, hIdx]
                  rw [hHForm]
                  simp only [List.append_assoc]
                  exact rdJHeader_in_enc binding start _
                have hJRoot : ZK60.J.Run.jDigOf root.toList = .ok root := by
                  simp [ZK60.J.Run.jDigOf]
                have hDecOpens : ZK60.J.Run.jDecOpens (groupReadR lr H tag g) 0
                    [s.core.maskRoot.toList, s.core.aRoot.toList, s.core.hRoot.toList, incoming.toList]
                    (c0 ++ (c1 ++ (c2 ++ (c3 ++ endTag.toList)))) =
                    .ok (plainM ++ (plainA ++ (plainH ++ (plainT ++ []))), endTag.toList) := by
                  simp only [ZK60.J.Run.jDecOpens, Bind.bind, Except.bind,
                    hReadM, ← hMEq, hReadA, ← hAEq, hReadH, ← hHEq, hReadT, ← hTEq]
                have hShFull : CoreShape g.g s.core :=
                  ⟨hsl, hslot, hmq, hmp, hmc, hmcol, hah, haG, hhG, haR, hhR⟩
                have hDecStage : decodeStage g binding start (encStage g binding start s endTag) = .ok (s, endTag) :=
                  decodeStage_enc g hgt hdom henc (by rw [hMag]; rfl) binding start s endTag hcan hShFull
                    (by rw [hBNone, hHasB]; rfl) (by rw [hClEq, hSClEq]; exact List.Forall₂.cons hclT .nil) hPlainLen
                have hRebuilt : (headBytes ++ (root.toList ++ (bodyBytes ++ (c0 ++ (c1 ++ (c2 ++ (c3 ++ endTag.toList))))))).take
                    ZK60.J.Blk.runHeader ++ (bodyBytes ++ ((plainM ++ (plainA ++ (plainH ++ (plainT ++ [])))) ++ endTag.toList)) =
                    encStage g binding start s endTag := by
                  rw [List.take_left' hHeadLen, hStageEq]
                  simp [List.append_assoc]
                unfold decodeInstalledJInR decodeJointIn
                rw [hEnv] at hWireLim ⊢
                simp only [hgeom, Bool.true_eq_false, ↓reduceIte, hWireLim, hHeadRd,
                  takeAppend root.toList _ root.2, hJRoot, takeAppend bodyBytes _ hBodyLen,
                  Bind.bind, Except.bind]
                have hTakeA : jTake 32 bodyBytes =
                    .ok (s.core.aRoot.toList, s.core.hRoot.toList ++ (s.core.maskRoot.toList ++ s.core.slots.flatMap encSlot)) :=
                  takeAppend s.core.aRoot.toList _ s.core.aRoot.2
                have hTakeH' : jTake 32 (s.core.hRoot.toList ++ (s.core.maskRoot.toList ++ s.core.slots.flatMap encSlot)) =
                    .ok (s.core.hRoot.toList, s.core.maskRoot.toList ++ s.core.slots.flatMap encSlot) :=
                  takeAppend s.core.hRoot.toList _ s.core.hRoot.2
                have hTakeM' : jTake 32 (s.core.maskRoot.toList ++ s.core.slots.flatMap encSlot) =
                    .ok (s.core.maskRoot.toList, s.core.slots.flatMap encSlot) :=
                  takeAppend s.core.maskRoot.toList _ s.core.maskRoot.2
                simp only [hTakeA, hTakeH', hTakeM', hDecOpens, hTakeEnd, ne_eq, not_true_eq_false, ↓reduceIte,
                  hRebuilt, hDecStage]

/-! ## Non-vacuity -/

/-- The fixture's column: index `0`, one zero value, salt `toyDig 1`, a depth-`0` path. -/
def fxColIW : Column := ⟨0, [Fp.zero], toyDig 1, []⟩

/-- Non-vacuity. Fixture: a root; premise: it is the fixture column's v2 leaf; conclusion: the one-column opening
meets `FirstColRootR lrV2` at depth `0`, and (failure control) not at the root `toyDig 0`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Dig
  premises r := r = colLeafR lrV2 toyH MTag.legacy [Fp.zero] (toyDig 1)
  honestAccepts r := FirstColRootR lrV2 toyH MTag.legacy 0 [fxColIW] r
    ∧ ¬ FirstColRootR lrV2 toyH MTag.legacy 0 [fxColIW] (toyDig 0)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨_, rfl, ⟨fxColIW, [], rfl, by decide, rfl⟩, ?_⟩
  rintro ⟨c, cs, hc, -, hroot⟩
  obtain ⟨rfl, -⟩ := List.cons.inj hc
  revert hroot
  decide +kernel

end ZK60.Lib.SegmentRun.JHonest.InWireRJ
