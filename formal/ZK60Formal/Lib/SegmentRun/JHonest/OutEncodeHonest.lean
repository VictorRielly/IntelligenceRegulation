/-
The OUT-C attachment is the producer's own joint tower, and the installed OUT-C writer is total on a segment that
passes its own shape check.

Route (b) for the last clause of `InstalledCover28Base.HonestSampleDetOk.hOutDet` (`attachVerified = some` and
`encodeInstalledJOut = .ok`):

1. `produceJointTower_verified`: the installed joint tower prover returns only bytes that the installed joint verifier
   (`jointVerifyX`) accepts from the same transcript, root and sites, with the ending it returns.
2. `attachVerified_iff`: for any witness algorithms whose joint opener is the installed prover (`TowerBackend.jointOpen`)
   and whose source root is the committed oracle's root, `attachVerified` succeeds exactly when the producer's own joint
   tower succeeds, with the same bytes and ending (the second verification is the first one repeated).
   `attach_iff_produce`: the same at the installed `NativeWiring.algorithms`. What remains of the attachment clause is
   the installed joint prover's success on the producer's sites (see the lane record, FINDING 4).
3. `encodeInstalledJOut_total`: the OUT-C writer succeeds on a segment that passes its own shape check, whose three
   retained openings are consistent trees' columns (`OutRetained`), with attached bytes of the joint wire's length
   (which `decodeJoint`, run by every accepting `jointVerifyX`, fixes: `jointBytes_length`).
4. Non-vacuity: `jointBytes_length` at a fixture geometry; failure fixture: wrong-length attached bytes are refused by
   `decodeJoint`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.InEncodeTotal
import ZK60Formal.Lib.SegmentRun.JHonest.NativeWiring
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.OutEncodeHonest

open ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV
open ZK60.B6b.TowerExec (JointGeo JointCfg jointWireLen decodeJoint SiteJ Role jointVerifyX)
open ZK60.Lib.SegmentRun.JHonest.PackTotal (ConsistentTree packOut_total)
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontier (Columns outColumns packOut outClearLen)
open private native_length_eq jOutColumnsLimit_val from ZK60Formal.Lib.SegmentRun.JHonest.PackTotal

private theorem obind_some {α β : Type} {x : Option α} {f : α → Option β} {y : β} (h : (x >>= f) = some y) :
    ∃ a, x = some a ∧ f a = some y := by
  cases x with
  | none => simp at h
  | some a => exact ⟨a, rfl, h⟩

/-! ## 1. The attachment is the producer's own joint tower -/

/-- **The installed joint tower prover returns only verified bytes**: its last step runs the installed joint verifier
on the bytes it returns, from the same transcript, root and sites, and returns that verifier's ending. -/
theorem produceJointTower_verified (H : HIn → Dig) (tags : Role → MTag) (C : JointCfg) (src : ProverTower.Committed)
    (claims : List SiteJ) (outer : Tr) (coins : ProverTower.TowerCoins) (bytes : List UInt8) (ending : Tr)
    (h : ProverTower.produceJointTower H tags C src claims outer coins = some (bytes, ending)) :
    jointVerifyX H tags C outer src.oracle.root claims bytes = some ending := by
  unfold ProverTower.produceJointTower at h
  obtain ⟨_, -, h⟩ := obind_some h
  obtain ⟨⟨_, child, ws⟩, -, h⟩ := obind_some h
  dsimp only at h
  obtain ⟨⟨target, terms⟩, -, h⟩ := obind_some h
  dsimp only at h
  obtain ⟨coeff, -, h⟩ := obind_some h
  obtain ⟨⟨fold, s⟩, -, h⟩ := obind_some h
  dsimp only at h
  obtain ⟨w2, -, h⟩ := obind_some h
  obtain ⟨⟨positions, _⟩, -, h⟩ := obind_some h
  dsimp only at h
  obtain ⟨columns, -, h⟩ := obind_some h
  obtain ⟨b2, -, h⟩ := obind_some h
  obtain ⟨⟨tail, _⟩, -, h⟩ := obind_some h
  dsimp only at h
  obtain ⟨e, hv, h⟩ := obind_some h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  exact hv

/-- **`attachVerified` is the producer's own joint tower**, for witness algorithms whose joint opener is the installed
prover and whose source root is the committed oracle's root. -/
theorem attachVerified_iff {Ω SrcC FP : Type} (A : InstalledProducer.WitnessAlgorithms Ω ProverTower.Committed SrcC FP)
    (H : HIn → Dig) (tags : Role → MTag) (key : Dig) (nttLog : ℕ) (coins : Ω → ProverTower.TowerCoins)
    (hOpen : ∀ ω src w t, A.jointOpen ω src w t =
      (ProverTower.produceJointTower H tags (InstalledProducer.attachmentCfg key nttLog) src w t (coins ω)).map
        Prod.fst)
    (hRoot : ∀ src, A.sourceRoot src = src.oracle.root)
    (ω : Ω) (src : ProverTower.Committed) (w : List SiteJ) (t : Tr) (out : List UInt8 × Tr) :
    InstalledProducer.attachVerified A H tags key nttLog ω src w t = some out ↔
      ProverTower.produceJointTower H tags (InstalledProducer.attachmentCfg key nttLog) src w t (coins ω) =
        some out := by
  constructor
  · intro h
    unfold InstalledProducer.attachVerified at h
    obtain ⟨bytes, hb, h⟩ := obind_some h
    obtain ⟨ended, he, h⟩ := obind_some h
    rw [hOpen] at hb
    obtain ⟨⟨b, e⟩, hp, hbe⟩ := Option.map_eq_some_iff.mp hb
    dsimp only at hbe
    subst hbe
    have hv := produceJointTower_verified H tags _ src w t (coins ω) b e hp
    rw [hRoot, hv] at he
    cases Option.some.inj he
    rw [hp]
    exact h
  · intro h
    obtain ⟨b, e⟩ := out
    have hv := produceJointTower_verified H tags _ src w t (coins ω) b e h
    unfold InstalledProducer.attachVerified
    rw [hOpen, h]
    show (jointVerifyX H tags (InstalledProducer.attachmentCfg key nttLog) t (A.sourceRoot src) w b >>=
      fun ended => some (b, ended)) = some (b, e)
    rw [hRoot, hv]
    rfl

/-- **At the installed algorithms** the attachment succeeds exactly when the producer's own joint tower succeeds on
the sample's joint coins. -/
theorem attach_iff_produce (C : NativeWiring.NativeConfig) {K : Type} [Field K] [Algebra ZK60.Circuit.GF K] (U : K)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := ZK60.Circuit.GF) U)) (s : NativeWiring.NativeSample)
    (src : ProverTower.Committed) (w : List SiteJ) (t : Tr) (out : List UInt8 × Tr) :
    InstalledProducer.attachVerified (NativeWiring.algorithms C U hbij) C.H C.towerTags C.jointKey C.nttLog s src w t =
      some out ↔
      ProverTower.produceJointTower C.H C.towerTags (InstalledProducer.attachmentCfg C.jointKey C.nttLog) src w t
        s.joint.switch = some out :=
  attachVerified_iff (NativeWiring.algorithms C U hbij) C.H C.towerTags C.jointKey C.nttLog
    (fun ω => ω.joint.switch) (fun _ _ _ _ => rfl) (fun _ => rfl) s src w t out

/-- An accepting joint verifier read attached bytes of exactly the joint wire's length. -/
theorem jointBytes_length (H : HIn → Dig) (tags : Role → MTag) (C : JointCfg) (outer : Tr) (root : Dig)
    (sites : List SiteJ) (bytes : List UInt8) (e : Tr) (h : jointVerifyX H tags C outer root sites bytes = some e) :
    bytes.length = jointWireLen C.geo := by
  unfold jointVerifyX ZK60.B6b.TowerExec.jointVerify at h
  obtain ⟨⟨fr, tl⟩, hd, -⟩ := obind_some h
  unfold decodeJoint at hd
  by_cases hl : bytes.length = jointWireLen C.geo
  · exact hl
  · rw [ite_eq_right hl] at hd
    cases hd

/-! ## 2. The OUT-C writer -/

/-- **One OUT-C retained group's columns are a consistent tree's** at the group's count of in-range positions, the
group's native bound below `2^32`. -/
def OutRetained (H : HIn → Dig) (tag : MTag) (g : StageGeom) (i : ℕ) (cols : List Column) : Prop :=
  ∃ (d : Columns) (lim : ℕ) (T : ConsistentTree H tag d) (positions : List ℕ),
    outColumns g i = some d ∧ OutWire.jOutColumnsLimit d.count d.rows d.depth = .ok lim ∧ lim < 2 ^ 32 ∧
    positions.length = d.count ∧ (∀ j ∈ positions, j < 2 ^ d.depth) ∧ cols = positions.map T.colOf

private theorem jTake_app (n : ℕ) (l r : List UInt8) (h : l.length = n) :
    ZK60.J.Run.jTake n (l ++ r) = .ok (l, r) := by
  subst h
  unfold ZK60.J.Run.jTake
  rw [ite_eq_left (by simp), List.take_left' rfl, List.drop_left' rfl]

private theorem dig_len (x : Dig) : x.toList.length = 32 := x.2

private theorem flatMap_len_const {α β : Type} (f : α → List β) (k : ℕ) :
    ∀ (xs : List α), (∀ x ∈ xs, (f x).length = k) → (xs.flatMap f).length = xs.length * k
  | [], _ => by simp
  | x :: xs, h => by
    rw [List.flatMap_cons, List.length_append, h x List.mem_cons_self,
      flatMap_len_const f k xs (fun y hy => h y (List.mem_cons_of_mem _ hy)), List.length_cons]
    ring

/-- A retained group packed: the clear words, the compact frontier's length and bytes, the native bytes as long as
the group's bound. -/
private theorem group_pack (H : HIn → Dig) (tag : MTag) (g : StageGeom) (i : ℕ) (cols : List Column)
    (clear : List UInt8) (hR : OutRetained H tag g i cols) (hClr : clear.length = outClearLen g i) :
    ∃ compact lim, compact.length ≤ lim ∧ (cols.flatMap encColumn).length = lim ∧
      packOut H tag g i (clear ++ cols.flatMap encColumn) = .ok (clear ++ leBytes 4 compact.length ++ compact) := by
  obtain ⟨d, lim, T, positions, hd, hlim, h32, hlen, hB, rfl⟩ := hR
  obtain ⟨compact, hcl, hp⟩ := packOut_total hd hlim h32 T positions hlen hB clear hClr
  refine ⟨compact, lim, hcl, ?_, hp⟩
  rw [native_length_eq T positions hB, hlen, (jOutColumnsLimit_val _ _ _ lim hlim).2]

/-- **The installed OUT-C writer succeeds** on a segment that passes its own shape check, whose three retained
openings are consistent trees' columns, with attached bytes of the joint wire's length. -/
theorem encodeInstalledJOut_total (H : HIn → Dig) (tag : MTag) (g : StageGeom) (J : JointGeo) (seg : StageSeg)
    (jointBytes : List UInt8) (binding start endTag : Dig)
    (hgeo : OutWire.jOutWireGeomOk g = true)
    (hval : InWire.validateStageWireShape g seg = .ok ())
    (hJ : jointBytes.length = jointWireLen J)
    (hM : OutRetained H tag g 0 seg.core.maskOpen.columns)
    (hA : OutRetained H tag g 1 seg.core.aOpen.columns)
    (hH : OutRetained H tag g 2 seg.core.hOpen.columns) :
    ∃ bytes, OutWire.encodeInstalledJOut g J (packOut H tag g) seg jointBytes binding start endTag = .ok bytes := by
  have hg := hgeo
  unfold OutWire.jOutWireGeomOk at hg
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hg
  obtain ⟨⟨-, -, hMag, hB⟩, hCl⟩ := hg
  obtain ⟨hgt, hsh, hcl, hbr⟩ := WriterShape.validate_shape g seg hval
  obtain ⟨bR, core, closes⟩ := seg
  dsimp only at hsh hcl hbr hM hA hH ⊢
  rw [hB] at hbr
  have hbR : bR = none := Option.not_isSome_iff_eq_none.mp (by simp [hbr])
  subst hbR
  rw [hCl] at hcl
  have hcls : closes = [] := List.forall₂_nil_left_iff.mp hcl
  subst hcls
  have hmag : g.magic.length = 8 := by rw [hMag]; rfl
  have hPL := HonestShield.encStage_length g hgt hmag binding start ⟨none, core, []⟩ endTag hsh (by rw [hB]; rfl)
    (by rw [hCl]; exact List.Forall₂.nil)
  have hSlotsLen := HonestShield.encSlots_length g.g hgt core hsh
  obtain ⟨-, -, hmq, hmp, hmc, hmcols, hAH, haG, hhG, haR, hhR⟩ := hsh
  obtain ⟨haP, haV, haC, haCols⟩ := hAH core.aOpen (by simp)
  obtain ⟨hhP, hhV, hhC, hhCols⟩ := hAH core.hOpen (by simp)
  have hMaskLen := HonestShield.encMask_length g.g core.maskOpen hmq hmp hmc hmcols
  have hALen := HonestShield.encHiding_length g.g.blk g.g.aGroups g.g.aRows core.aOpen
    ⟨haG, haV, haP, haC, fun c hc => ⟨(haCols c hc).1, haR c hc, (haCols c hc).2⟩⟩
  have hHLen := HonestShield.encHiding_length g.g.blk g.g.hGroups g.g.hRows core.hOpen
    ⟨hhG, hhV, hhP, hhC, fun c hc => ⟨(hhCols c hc).1, hhR c hc, (hhCols c hc).2⟩⟩
  -- the clear words of each group
  set mC : List UInt8 := encFp2s core.maskOpen.q ++ encFp2s core.maskOpen.prox with hmC
  set aC : List UInt8 := core.aOpen.groupVecs.flatMap encFp2s ++ encFp2s core.aOpen.proxVec with haC'
  set hC : List UInt8 := core.hOpen.groupVecs.flatMap encFp2s ++ encFp2s core.hOpen.proxVec with hhC'
  have hmCl : mC.length = outClearLen g 0 := by
    rw [hmC, List.length_append, HonestShield.encFp2s_length, HonestShield.encFp2s_length, hmq, hmp]
    show _ = 2 * g.g.maskVec * 16
    ring
  have haCl : aC.length = outClearLen g 1 := by
    rw [haC', List.length_append, flatMap_len_const encFp2s (g.g.blk.vec * 16) core.aOpen.groupVecs
      (fun v hv => by rw [HonestShield.encFp2s_length, haV v hv]), HonestShield.encFp2s_length, haP, haG]
    show _ = (g.g.aGroups + 1) * g.g.blk.vec * 16
    ring
  have hhCl : hC.length = outClearLen g 2 := by
    rw [hhC', List.length_append, flatMap_len_const encFp2s (g.g.blk.vec * 16) core.hOpen.groupVecs
      (fun v hv => by rw [HonestShield.encFp2s_length, hhV v hv]), HonestShield.encFp2s_length, hhP, hhG]
    show _ = (g.g.hGroups + 1) * g.g.blk.vec * 16
    ring
  obtain ⟨c0, l0, hc0, hn0, hp0⟩ := group_pack H tag g 0 _ mC hM hmCl
  obtain ⟨c1, l1, hc1, hn1, hp1⟩ := group_pack H tag g 1 _ aC hA haCl
  obtain ⟨c2, l2, hc2, hn2, hp2⟩ := group_pack H tag g 2 _ hC hH hhCl
  -- the plain stage bytes, cut into prefix, the three openings and the end tag
  set hdr : List UInt8 := g.magic ++ (binding.toList ++ (le64 (UInt64.ofNat g.total) ++
    (le64 (UInt64.ofNat g.index) ++ (start.toList ++ (core.aRoot.toList ++ (core.hRoot.toList ++
    (core.maskRoot.toList ++ core.slots.flatMap encSlot))))))) with hhdr
  set mB : List UInt8 := mC ++ core.maskOpen.columns.flatMap encColumn with hmB
  set aB : List UInt8 := aC ++ core.aOpen.columns.flatMap encColumn with haB
  set hB' : List UInt8 := hC ++ core.hOpen.columns.flatMap encColumn with hhB
  have hPlain : encStage g binding start ⟨none, core, []⟩ endTag = hdr ++ (mB ++ (aB ++ (hB' ++ endTag.toList))) := by
    simp only [hhdr, hmB, haB, hhB, hmC, haC', hhC', encStage, encCore, encMask, encHiding, encOpt,
      List.flatMap_nil, List.append_assoc, List.nil_append]
  have hHdrLen : hdr.length = OutWire.jOutWirePrefix g := by
    simp only [hhdr, List.length_append, hmag, dig_len, le64_length, hSlotsLen, OutWire.jOutWirePrefix,
      ZK60.J.Blk.runHeader]
    omega
  have hmBL : mB.length = g.g.maskLen := by
    rw [← hMaskLen, hmB, hmC]
    simp only [encMask, List.length_append]
    omega
  have haBL : aB.length = g.g.blk.openingLen g.g.aGroups g.g.aRows := by
    rw [← hALen, haB, haC']
    simp only [encHiding, List.length_append]
    omega
  have hhBL : hB'.length = g.g.blk.openingLen g.g.hGroups g.g.hRows := by
    rw [← hHLen, hhB, hhC']
    simp only [encHiding, List.length_append]
    omega
  rw [hPlain] at hPL
  unfold OutWire.encodeInstalledJOut
  rw [hgeo, ite_eq_right (by decide), ite_eq_right (by simp), ite_eq_right (not_not.mpr hJ)]
  dsimp only [Bind.bind, Except.bind]
  rw [hPlain, ite_eq_right (not_not.mpr hPL), jTake_app _ hdr _ hHdrLen]
  dsimp only
  rw [jTake_app _ mB _ hmBL]
  dsimp only
  rw [hmB, hp0]
  dsimp only
  rw [jTake_app _ aB _ haBL]
  dsimp only
  rw [haB, hp1]
  dsimp only
  rw [jTake_app _ hB' _ hhBL]
  dsimp only
  rw [hhB, hp2]
  dsimp only
  have hE := jTake_app 32 endTag.toList [] (dig_len endTag)
  rw [List.append_nil] at hE
  rw [hE]
  dsimp only
  split
  · rename_i hbad
    exfalso
    simp only [List.isEmpty_nil, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hbad
    unfold OutWire.jOutWireLimit at hbad
    simp only [List.length_append, leBytes_length, dig_len, hHdrLen, hJ] at hbad hPL
    rw [hmB, haB, hhB] at hPL
    simp only [List.length_append, hn0, hn1, hn2] at hPL
    omega
  · exact ⟨_, rfl⟩

/-! ## 3. Non-vacuity and failure fixture -/

private def fDig (n : UInt8) : Dig := ⟨List.replicate 32 n, by simp⟩
private def fTag : MTag := ⟨some (fDig 3), some (fDig 5), some (fDig 7)⟩
private def fHash (q : HIn) : Dig :=
  fDig (11 * q.msg.headD 0 + 23 * q.msg[32]?.getD 0 + (q.key.map (fun d => d.toList.headD 0)).getD 0)
private def fCol (n : ℕ) : Column :=
  ⟨0, [Fp.new (UInt64.ofNat (n + 1))], fDig (UInt8.ofNat (12 + n)), []⟩
private def fRoot (n : ℕ) : Dig := saltLeaf fHash fTag (colDigest fHash fTag (fCol n).col) (fCol n).salt

/-- An OUT-C geometry: one slot, one-column openings of one row at depth `0`, no close. -/
private def fStage : StageGeom :=
  ⟨ZK60.J.Blk.jMagic, ⟨[(0, 0, 1)], [1], 1, 1, 1, 0, 1, ⟨1, 1, 1, 0⟩, 0, 1, 0, 1, 0⟩,
    false, [], ZK60.J.segments, ZK60.J.outIndex⟩

private def fSeg : StageSeg :=
  ⟨none, ⟨fRoot 1, fRoot 2, fRoot 0, [⟨Fp2.one, [], [Fp2.zero]⟩],
    ⟨[Fp2.zero], [Fp2.one], [fCol 0]⟩, ⟨[], [Fp2.one], [fCol 1]⟩, ⟨[], [Fp2.zero], [fCol 2]⟩⟩, []⟩

private theorem fCol_canon (n : ℕ) : ColCanon (fCol n) := by
  intro x hx
  simp only [fCol, List.mem_singleton] at hx
  rw [hx]
  exact Fp.new_canon _

private theorem fRetained (i n : ℕ) (hi : i < 3) : OutRetained fHash fTag fStage i [fCol n] := by
  have hd : outColumns fStage i = some ⟨1, 1, 0⟩ := by interval_cases i <;> rfl
  refine ⟨⟨1, 1, 0⟩, 48, InEncodeTotal.leafTree fHash fTag (fCol n) 1 (fCol_canon n) rfl rfl rfl, [0], hd,
    by decide, by norm_num, rfl, ?_, rfl⟩
  intro j hj
  simp only [List.mem_singleton] at hj
  subst hj
  show 0 < 2 ^ 0
  norm_num

/-- Failure fixture: attached bytes of the wrong length are refused. -/
theorem writer_refuses_bad_attachment :
    OutWire.encodeInstalledJOut fStage OutWire.shield3bOutJointGeo (packOut fHash fTag fStage) fSeg []
      (fDig 7) (fDig 8) (fDig 9) = .error "joint attachment extent" := by decide +kernel

/-- Non-vacuity: at the fixture geometry the writer's premises hold (geometry check, its own shape check, attached
bytes of the joint wire's length, three one-leaf retained groups) and the theorem gives the writer's acceptance. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List UInt8
  premises jb := OutWire.jOutWireGeomOk fStage = true ∧ InWire.validateStageWireShape fStage fSeg = .ok () ∧
    jb.length = jointWireLen OutWire.shield3bOutJointGeo ∧
    OutRetained fHash fTag fStage 0 fSeg.core.maskOpen.columns ∧
    OutRetained fHash fTag fStage 1 fSeg.core.aOpen.columns ∧ OutRetained fHash fTag fStage 2 fSeg.core.hOpen.columns
  honestAccepts jb := ∃ bytes, OutWire.encodeInstalledJOut fStage OutWire.shield3bOutJointGeo
    (packOut fHash fTag fStage) fSeg jb (fDig 7) (fDig 8) (fDig 9) = .ok bytes

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  have hgeo : OutWire.jOutWireGeomOk fStage = true := by decide +kernel
  have hval : InWire.validateStageWireShape fStage fSeg = .ok () := by decide +kernel
  have hJ : (List.replicate (jointWireLen OutWire.shield3bOutJointGeo) (0 : UInt8)).length =
      jointWireLen OutWire.shield3bOutJointGeo := List.length_replicate
  refine ⟨_, ⟨hgeo, hval, hJ, fRetained 0 0 (by norm_num), fRetained 1 1 (by norm_num),
    fRetained 2 2 (by norm_num)⟩, ?_⟩
  exact encodeInstalledJOut_total fHash fTag fStage _ fSeg _ (fDig 7) (fDig 8) (fDig 9) hgeo hval hJ
    (fRetained 0 0 (by norm_num)) (fRetained 1 1 (by norm_num)) (fRetained 2 2 (by norm_num))

end ZK60.Lib.SegmentRun.JHonest.OutEncodeHonest
