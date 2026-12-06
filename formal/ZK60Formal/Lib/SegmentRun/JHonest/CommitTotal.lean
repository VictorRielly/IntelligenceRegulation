/-
D102 step 8 (J8 honest producer completeness — Option `(c)` Phase 1, deterministic totality piece 1):
**deterministic totality of the installed source commitments, entry binding, and endpoint opener guards**:

* `JointCoinsOk`, `startOf_total`, `startOf_fromAdmissible_total`: discharges `hst0 : startOf P s t = some st0` in
  `ReleaseRefusal.release_refusal_cover` together with all initial `freshJState` invariants (`cursor = .inC`,
  `root = none`, `binding = t.state`, `transcript = t`, `pairs.agrees s.prepared`, `joint = ⟨0, []⟩`, sealed
  `sourceSeal.source.oracle.shape = shield3bOutJointGeo.src`);
* `enterJIn_total` and `clsStart_key_isSome`: `Bookends.enterJIn` succeeds unconditionally at any keyed `.inC`
  unbound state (and `clsStart domain (some k) hw H stmt` is always keyed);
* `packSource_total`, `packSource_shieldA_total`, `packSource_shieldH_total`, `commitA_total`,
  `commitH_total_of_words`: deterministic totality of `/2` block source packing and `A`/`H` commitments
  (`ProverBlockTower.commitA` / `commitH`, matching `NativeWiring.algorithms.blockRoots` and `blockOpen`);
* `maskFrom_total`, `pcsFrom_total`, `tokenFrom_total`: deterministic totality of all endpoint opener root/depth
  guards (`OpeningBackends`).

No probability bound (deterministic Phase 1). Non-vacuity witness & negative control (`nonVacuitySpec`, `nonVacuity`):
valid minimal `SourceWords` passes `packSource`, while an empty `sourcePads` list causes `commitJointSource` to
return `none`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.ReleaseRefusal
import ZK60Formal.Lib.SegmentRun.JHonest.InstalledPremises
import ZK60Formal.Lib.SegmentRun.JHonest.EndpointWireReadbackI
import ZK60Formal.RunAbsHdr
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JHonest.CommitTotal

open ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.B6b.TowerExec ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Circuit (GF)
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.OutWire (shield3bOutJointGeo)
open ZK60.Lib.SegmentRun.JHonest.InstalledProducer (attachmentCfg)
open ZK60.Lib.SegmentRun.JHonest.BlockSources (SourceLayout SourceWords packedWords packSource shieldA shieldH)
open ZK60.Lib.SegmentRun.JHonest.EndpointWireReadbackI
  (blockFirstGeometry_eq commitH_total commitJointSource_total)
open ZK60.Lib.SegmentRun.JHonest.OpeningBackends (CommitShape maskRootOf maskFrom pcsFrom tokenFrom)
open ZK60.Lib.SegmentRun.JHonest.ReleaseRefusal (startOf)
open ZK60.RunShape (classifySpecP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.ProtocolClassify (ClsHdrW ClsStmt clsStart)

/-! ## 1. Canonical-word helpers -/

theorem fp_fromBase_canon (w : Fp) (hw : w.v < P64) : canon (Fp2.fromBase w) = true := by
  simp only [canon, Fp2.fromBase, Fp.zero, Bool.and_eq_true]
  exact ⟨decide_eq_true (UInt64.lt_iff_toNat_lt.mp hw), decide_eq_true (by show (0 : ℕ) < P64.toNat; decide)⟩

theorem fp_fromBase_c1_zero (w : Fp) : ((Fp2.fromBase w).c1 == Fp.zero) = true := by
  simp [Fp2.fromBase]

theorem fp_new_canon (x : UInt64) : (Fp.new x).v < P64 := by
  rw [UInt64.lt_iff_toNat_lt]
  unfold Fp.new
  split
  · rename_i h
    have hge : P64 ≤ x := h
    have hgeN : P64.toNat ≤ x.toNat := UInt64.le_iff_toNat_le.mp hge
    have hsub : (x - P64).toNat = x.toNat - P64.toNat := UInt64.toNat_sub_of_le x P64 hge
    have hlt2 : x.toNat < 2 ^ 64 := x.toNat_lt
    have hp : P64.toNat = 18446744069414584321 := by decide
    change (x - P64).toNat < P64.toNat
    omega
  · rename_i h
    have hlt : x.toNat < P64.toNat := Nat.lt_of_not_ge (fun hge => h (UInt64.le_iff_toNat_le.mpr hge))
    exact hlt

theorem fp_fromI64_canon (z : ℤ) : (Fp.fromI64 z).v < P64 := by
  unfold Fp.fromI64
  split <;> exact fp_new_canon _

theorem planeWord_canon (state : shieldS0.Pos → ℤ) (i : Fin width) :
    (ShieldSample.planeWord state i).v < P64 := by
  unfold ShieldSample.planeWord
  split
  · exact fp_fromI64_canon _
  · decide

theorem all_fromBase_canon (xs : List Fp) (h : ∀ w ∈ xs, w.v < P64) :
    (xs.map Fp2.fromBase).all canon = true := by
  rw [List.all_eq_true]
  intro x hx
  rcases List.mem_map.mp hx with ⟨w, hw, rfl⟩
  exact fp_fromBase_canon w (h w hw)

theorem all_fromBase_c1_zero (xs : List Fp) :
    (xs.map Fp2.fromBase).all (fun x => x.c1 == Fp.zero) = true := by
  rw [List.all_eq_true]
  intro x hx
  rcases List.mem_map.mp hx with ⟨w, _, rfl⟩
  exact fp_fromBase_c1_zero w

/-! ## 2. Joint source commitment & `startOf` totality (`hst0` in `release_refusal_cover`) -/

/-- Canonical and exact-length coin predicate for the installed joint source commitment (`startOf`). -/
structure JointCoinsOk (s : NativeWiring.NativeSample) : Prop where
  msgCanon : ∀ w ∈ s.prepared.message, w.v < P64
  pairCanon : ∀ p ∈ s.prepared.pairs, p.1.v < P64 ∧ p.2.v < P64
  unusedCanon : ∀ i : Fin pairFillerCount, (s.unusedJoint i).v < P64
  padsLen : s.joint.sourcePads.length = shield3bOutJointGeo.src.rows * shield3bOutJointGeo.src.pads
  padsCanon : ∀ w ∈ s.joint.sourcePads, w.v < P64
  uLen : s.joint.sourceU.length = shield3bOutJointGeo.src.maskWords + shield3bOutJointGeo.src.pads
  uCanon : ∀ x ∈ s.joint.sourceU, canon x = true

theorem filled_canon (s : NativeWiring.NativeSample) (hok : JointCoinsOk s) :
    ∀ w ∈ s.prepared.filled s.unusedJoint, w.v < P64 := by
  intro w hw
  unfold PreparedPairSource.filled PreparedPairSource.packed packOwned at hw
  simp only [List.mem_append, List.mem_flatMap, List.mem_ofFn] at hw
  rcases hw with (hm | ⟨p, hp, hpm⟩) | ⟨i, rfl⟩
  · exact hok.msgCanon w hm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
    rcases hpm with rfl | rfl
    · exact (hok.pairCanon p hp).1
    · exact (hok.pairCanon p hp).2
  · exact hok.unusedCanon i

theorem jointSourceRowsOk (s : NativeWiring.NativeSample) (hok : JointCoinsOk s) :
    ProverCommit.sourceRowsOk shield3bOutJointGeo.src
      ⟨(s.prepared.filled s.unusedJoint).map Fp2.fromBase,
        s.joint.sourcePads.map Fp2.fromBase, s.joint.sourceU⟩ = true := by
  have hlen : (s.prepared.filled s.unusedJoint).length =
      shield3bOutJointGeo.src.rows * shield3bOutJointGeo.src.width := by
    have hf := s.prepared.filled_length s.unusedJoint
    change (s.prepared.filled s.unusedJoint).length = logicalRows * width
    exact hf
  have h3 : ((s.prepared.filled s.unusedJoint).map Fp2.fromBase ++
      s.joint.sourcePads.map Fp2.fromBase ++ s.joint.sourceU).all canon = true := by
    rw [List.all_append, List.all_append, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨all_fromBase_canon _ (filled_canon s hok), all_fromBase_canon _ hok.padsCanon⟩,
      List.all_eq_true.mpr hok.uCanon⟩
  have h4 : ((s.prepared.filled s.unusedJoint).map Fp2.fromBase ++
      s.joint.sourcePads.map Fp2.fromBase).all (fun x => x.c1 == Fp.zero) = true := by
    rw [List.all_append, Bool.and_eq_true]
    exact ⟨all_fromBase_c1_zero _, all_fromBase_c1_zero _⟩
  unfold ProverCommit.sourceRowsOk ProverCommit.sourceRowsOkWith
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.length_map, hlen, hok.padsLen, hok.uLen,
    h3, h4, or_true, and_true]
  decide

/-- **`startOf` is deterministic and total** whenever `JointCoinsOk s` holds, discharging `hst0` in
`ReleaseRefusal.release_refusal_cover` together with all initial `freshJState` invariants. -/
theorem startOf_total (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (t : Tr)
    (hok : JointCoinsOk s) :
    ∃ st0, startOf P s t = some st0
      ∧ st0.cursor = .inC ∧ st0.root = none ∧ st0.binding = t.state ∧ st0.transcript = t
      ∧ st0.joint = ⟨0, []⟩ ∧ st0.owner.pairs.agrees s.prepared
      ∧ st0.owner.pairs.next = 0 ∧ st0.owner.sourceSeal.root = st0.owner.sourceSeal.source.oracle.root
      ∧ st0.owner.sourceSeal.source.oracle.shape = shield3bOutJointGeo.src := by
  obtain ⟨c, hc, hshp, _⟩ := commitJointSource_total P.H P.towerTags P.jointKey 21
    s.joint.sourcePads s.joint.sourceU s.joint.sourceSalt (s.prepared.filled s.unusedJoint)
    (jointSourceRowsOk s hok)
  let sSeal : Bookends.SealedJSource ProverTower.Committed := ⟨c, c.oracle.root, s.prepared, s.unusedJoint⟩
  refine ⟨Bookends.freshJState t.state t sSeal, ?_, rfl, rfl, rfl, rfl, rfl,
    s.prepared.start_agrees, rfl, rfl, hshp⟩
  unfold startOf InstalledProducer.start InstalledProducer.startWithCommit Bookends.sealJSource
  have hcomm : (NativeWiring.algorithms (NativeWiring.shieldConfig P) ZK60.ProtocolClassify.shdP_U
      ZK60.ProtocolClassify.shdP_hbij).commit s (s.prepared.filled s.unusedJoint) = some c := hc
  simp only [hcomm, Option.map_some, Option.bind_eq_bind, Option.bind_some]
  rfl

theorem prepare_msgCanon (traj : Fin planes → shieldS0.Pos → ℤ) (pair : Fin sites → Fp2)
    (w : Fp) (hw : w ∈ (ShieldSample.prepare traj pair).message) : w.v < P64 := by
  unfold ShieldSample.prepare at hw
  dsimp only at hw
  rw [List.mem_flatten] at hw
  rcases hw with ⟨row, hrow, hw'⟩
  rw [List.mem_ofFn] at hrow
  rcases hrow with ⟨k, rfl⟩
  rw [List.mem_ofFn] at hw'
  rcases hw' with ⟨i, rfl⟩
  exact planeWord_canon (traj k) i

theorem prepare_pairCanon (traj : Fin planes → shieldS0.Pos → ℤ) (pair : Fin sites → Fp2)
    (hPair : ∀ i : Fin sites, (pair i).c0.v < P64 ∧ (pair i).c1.v < P64)
    (p : Fp × Fp) (hp : p ∈ (ShieldSample.prepare traj pair).pairs) : p.1.v < P64 ∧ p.2.v < P64 := by
  unfold ShieldSample.prepare at hp
  dsimp only at hp
  rw [List.mem_ofFn] at hp
  rcases hp with ⟨i, rfl⟩
  exact hPair i

/-- **`ShieldSample.fromAdmissible` satisfies `JointCoinsOk`** purely from canonical coin limbs and lengths on `d`. -/
theorem fromAdmissible_jointCoinsOk (P : NativeWiring.ShieldInstance) (hR : ShieldU1Run P.statement)
    (hWeights : ∀ b ∈ P.statement.blks, b.pub.Valid) (hIn : P.statement.inp.Valid) (hOut : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict) (d : ShieldSample.Draws)
    (hPair : ∀ i : Fin sites, (d.pairs i).c0.v < P64 ∧ (d.pairs i).c1.v < P64)
    (hUnused : ∀ i : Fin pairFillerCount, (d.jointUnused i).v < P64)
    (hPadsLen : d.joint.sourcePads.length = shield3bOutJointGeo.src.rows * shield3bOutJointGeo.src.pads)
    (hPadsCanon : ∀ w ∈ d.joint.sourcePads, w.v < P64)
    (hULen : d.joint.sourceU.length = shield3bOutJointGeo.src.maskWords + shield3bOutJointGeo.src.pads)
    (hUCanon : ∀ x ∈ d.joint.sourceU, canon x = true) :
    JointCoinsOk (ShieldSample.fromAdmissible P hR hWeights hIn hOut tok hv d) where
  msgCanon w hw := prepare_msgCanon _ d.pairs w hw
  pairCanon p hp := prepare_pairCanon _ d.pairs hPair p hp
  unusedCanon := hUnused
  padsLen := hPadsLen
  padsCanon := hPadsCanon
  uLen := hULen
  uCanon := hUCanon

/-- **`startOf` totality specialized to `ShieldSample.fromAdmissible`.** -/
theorem startOf_fromAdmissible_total (P : NativeWiring.ShieldInstance) (hR : ShieldU1Run P.statement)
    (hWeights : ∀ b ∈ P.statement.blks, b.pub.Valid) (hIn : P.statement.inp.Valid) (hOut : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict) (d : ShieldSample.Draws) (t : Tr)
    (hPair : ∀ i : Fin sites, (d.pairs i).c0.v < P64 ∧ (d.pairs i).c1.v < P64)
    (hUnused : ∀ i : Fin pairFillerCount, (d.jointUnused i).v < P64)
    (hPadsLen : d.joint.sourcePads.length = shield3bOutJointGeo.src.rows * shield3bOutJointGeo.src.pads)
    (hPadsCanon : ∀ w ∈ d.joint.sourcePads, w.v < P64)
    (hULen : d.joint.sourceU.length = shield3bOutJointGeo.src.maskWords + shield3bOutJointGeo.src.pads)
    (hUCanon : ∀ x ∈ d.joint.sourceU, canon x = true) :
    ∃ st0, startOf P (ShieldSample.fromAdmissible P hR hWeights hIn hOut tok hv d) t = some st0
      ∧ st0.cursor = .inC ∧ st0.root = none ∧ st0.binding = t.state ∧ st0.transcript = t := by
  obtain ⟨st0, hst, hc, hr, hb, ht, _⟩ := startOf_total P _ t
    (fromAdmissible_jointCoinsOk P hR hWeights hIn hOut tok hv d hPair hUnused hPadsLen hPadsCanon hULen hUCanon)
  exact ⟨st0, hst, hc, hr, hb, ht⟩

/-! ## 3. `enterJIn` and keyed `clsStart` totality -/

theorem runOps_key (H : HIn → Dig) (t : Tr) (ops : List Op) :
    (runOps H t ops).key = t.key := by
  induction ops generalizing t with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | absorb l d => exact ih (t.absorb H l d)
    | squeeze => exact ih (t.squeeze H).2

/-- **`clsStart` with a non-`none` key always yields a keyed transcript.** -/
theorem clsStart_key_isSome {Hdr : Type} (domain : List UInt8) (k : Dig) (hw : Hdr → ClsHdrW)
    (H : HIn → Dig) (stmt : ClsStmt Hdr) :
    (clsStart domain (some k) hw H stmt).key.isSome = true := by
  unfold clsStart
  rw [runOps_key]
  rfl

/-- **`Bookends.enterJIn` is deterministic and total** at every unbound keyed `.inC` state. -/
theorem enterJIn_total {Source : Type} (H : HIn → Dig) (stmtD : Dig → Dig)
    (st : JRunInterface.State (Bookends.Owner Source))
    (hc : st.cursor = .inC) (hr : st.root = none) (hk : st.transcript.key.isSome = true) :
    Bookends.enterJIn H stmtD st =
      .ok ⟨posTag H st.transcript,
        ⟨st.cursor, jBindRootC H stmtD st.binding st.owner.sourceSeal.root st.transcript,
          st.binding, some st.owner.sourceSeal.root, st.joint, st.owner⟩⟩ := by
  unfold Bookends.enterJIn
  rw [ite_eq_left_iff]
  intro h
  exact absurd ⟨hc, hr, hk⟩ h

/-! ## 4. Block `/2` source packing (`packSource`) and `commitA` / `commitH` totality -/

/-- Canonical and exact-length predicate for a compact block source `SourceWords` under layout `g`. -/
structure SourceWordsOk (g : SourceLayout) (v : SourceWords) : Prop where
  dataLen : v.data.length = g.messageWords
  pairsLen : v.pairs.length = g.count
  unusedLen : v.unused.length = g.capacity - g.used
  dataCanon : ∀ w ∈ v.data, w.v < P64
  pairsCanon : ∀ p ∈ v.pairs, p.c0.v < P64 ∧ p.c1.v < P64
  unusedCanon : ∀ w ∈ v.unused, w.v < P64

theorem packedWords_length (g : SourceLayout) (v : SourceWords) (huse : g.used ≤ g.capacity)
    (hok : SourceWordsOk g v) : (packedWords v).length = g.capacity := by
  unfold packedWords
  have hp : (v.pairs.flatMap (fun p => [p.c0, p.c1])).length = 2 * v.pairs.length := by
    induction v.pairs with
    | nil => simp
    | cons a t ih => simp [ih]; omega
  rw [List.length_append, List.length_append, hp, hok.dataLen, hok.pairsLen, hok.unusedLen]
  change g.used + (g.capacity - g.used) = g.capacity
  omega

theorem packedWords_canon (g : SourceLayout) (v : SourceWords) (hok : SourceWordsOk g v) :
    (packedWords v).all (fun w => decide (w.v < P64)) = true := by
  rw [List.all_eq_true]
  intro w hw
  rw [decide_eq_true_eq]
  unfold packedWords at hw
  simp only [List.mem_append, List.mem_flatMap] at hw
  rcases hw with (hd | ⟨p, hp, hpm⟩) | hu
  · exact hok.dataCanon w hd
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
    rcases hpm with rfl | rfl
    · exact (hok.pairsCanon p hp).1
    · exact (hok.pairsCanon p hp).2
  · exact hok.unusedCanon w hu

/-- **`BlockSources.packSource` is deterministic and total** on valid `SourceWordsOk g v`. -/
theorem packSource_total (g : SourceLayout) (v : SourceWords)
    (hg : 0 < g.legacyLog ∧ g.legacyLog < 64 ∧ 0 < g.packedLog ∧ g.packedLog < 64 ∧ 0 < g.dataRows)
    (huse : g.used ≤ g.capacity) (hok : SourceWordsOk g v) :
    packSource g v = some (packedWords v) := by
  unfold packSource
  have h1 : 0 < g.legacyLog ∧ g.legacyLog < 64 ∧ 0 < g.packedLog ∧ g.packedLog < 64 ∧
      0 < g.dataRows ∧ v.data.length = g.messageWords ∧ v.pairs.length = g.count ∧
      v.unused.length = g.capacity - g.used :=
    ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2, hok.dataLen, hok.pairsLen, hok.unusedLen⟩
  have h2 : (packedWords v).length = g.capacity ∧ (packedWords v).all (fun w => decide (w.v < P64)) = true :=
    ⟨packedWords_length g v huse hok, packedWords_canon g v hok⟩
  simp only [h1, h2, guard, pure, Option.bind_eq_bind]
  rfl

theorem packSource_shieldA_total (v : SourceWords) (hok : SourceWordsOk shieldA v) :
    packSource shieldA v = some (packedWords v) :=
  packSource_total shieldA v (by decide) (by decide) hok

theorem packSource_shieldH_total (v : SourceWords) (hok : SourceWordsOk shieldH v) :
    packSource shieldH v = some (packedWords v) :=
  packSource_total shieldH v (by decide) (by decide) hok

/-- **`ProverBlockTower.commitA` is total** at the installed block geometry on canonical well-sized `A` data + pads. -/
theorem commitA_total (H : HIn → Dig) (tags : Role → MTag) (key : Dig) (nttLog : ℕ)
    (data pads : List Fp) (salts : ℕ → Dig)
    (hdLen : data.length = shpAV2.rows * shpAV2.width) (hdCanon : ∀ w ∈ data, w.v < P64)
    (hpLen : pads.length = shpAV2.rows * shpAV2.pads) (hpCanon : ∀ w ∈ pads, w.v < P64) :
    ∃ c, ProverBlockTower.commitA H tags (TowerBackend.blockFirstGeometry key nttLog) data pads salts = some c ∧
      c.oracle.shape = shpAV2 ∧ c.oracle.salts = salts := by
  have h3 : (data.map Fp2.fromBase ++ pads.map Fp2.fromBase ++ []).all canon = true := by
    rw [List.append_nil, List.all_append, Bool.and_eq_true]
    exact ⟨all_fromBase_canon _ hdCanon, all_fromBase_canon _ hpCanon⟩
  have h4 : (data.map Fp2.fromBase ++ pads.map Fp2.fromBase).all (fun x => x.c1 == Fp.zero) = true := by
    rw [List.all_append, Bool.and_eq_true]
    exact ⟨all_fromBase_c1_zero _, all_fromBase_c1_zero _⟩
  have hok : ProverCommit.sourceRowsOk shpAV2 ⟨data.map Fp2.fromBase, pads.map Fp2.fromBase, []⟩ = true := by
    unfold ProverCommit.sourceRowsOk ProverCommit.sourceRowsOkWith
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.length_map, hdLen, hpLen,
      h3, h4, or_true, and_true]
    decide
  have hga : (TowerBackend.blockFirstGeometry key nttLog).a = shpAV2 := by
    rw [blockFirstGeometry_eq]
  obtain ⟨o, ho, hs, hsalt⟩ := ProverCommit.commitRowsWith_total H tags shpAV2 shpAV2.maskWords
    ⟨data.map Fp2.fromBase, pads.map Fp2.fromBase, []⟩ salts hok (fun h => absurd h (by decide))
  refine ⟨⟨⟨data.map Fp2.fromBase, pads.map Fp2.fromBase, []⟩, o⟩, ?_, hs, hsalt⟩
  unfold ProverBlockTower.commitA ProverTower.commitSource ProverCommit.commitRows
  rw [hga, ho]
  rfl

/-- **`ProverBlockTower.commitH` is total** at the installed block geometry on canonical well-sized `H` data + pads + `u`. -/
theorem commitH_total_of_words (H : HIn → Dig) (tags : Role → MTag) (key : Dig) (nttLog : ℕ)
    (data pads : List Fp) (u : List Fp2) (salts : ℕ → Dig)
    (hdLen : data.length = shpHV2.rows * shpHV2.width) (hdCanon : ∀ w ∈ data, w.v < P64)
    (hpLen : pads.length = shpHV2.rows * shpHV2.pads) (hpCanon : ∀ w ∈ pads, w.v < P64)
    (huLen : u.length = (TowerBackend.blockFirstGeometry key nttLog).uWords + shpHV2.pads)
    (huCanon : ∀ x ∈ u, canon x = true) :
    ∃ c, ProverBlockTower.commitH H tags (TowerBackend.blockFirstGeometry key nttLog) data pads u salts = some c ∧
      c.oracle.shape = shpHV2 ∧ c.oracle.salts = salts := by
  have hgh : (TowerBackend.blockFirstGeometry key nttLog).h = shpHV2 := by
    rw [blockFirstGeometry_eq]
  have h3 : (data.map Fp2.fromBase ++ pads.map Fp2.fromBase ++ u).all canon = true := by
    rw [List.all_append, List.all_append, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨all_fromBase_canon _ hdCanon, all_fromBase_canon _ hpCanon⟩, List.all_eq_true.mpr huCanon⟩
  have h4 : (data.map Fp2.fromBase ++ pads.map Fp2.fromBase).all (fun x => x.c1 == Fp.zero) = true := by
    rw [List.all_append, Bool.and_eq_true]
    exact ⟨all_fromBase_c1_zero _, all_fromBase_c1_zero _⟩
  have hok : ProverCommit.sourceRowsOkWith (TowerBackend.blockFirstGeometry key nttLog).h
      (TowerBackend.blockFirstGeometry key nttLog).uWords
      ⟨data.map Fp2.fromBase, pads.map Fp2.fromBase, u⟩ = true := by
    rw [hgh]
    unfold ProverCommit.sourceRowsOkWith
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.length_map, hdLen, hpLen, huLen,
      h3, h4, or_true, and_true]
    exact ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, trivial, trivial, rfl⟩, by decide⟩
  exact commitH_total H tags key nttLog data pads u salts hok

/-! ## 5. Endpoint opener guard totality (`maskFrom`, `pcsFrom`, `tokenFrom`) -/

theorem maskFrom_total (H : HIn → Dig) (tag : MTag) {K : Type} [Field K] [Algebra GF K]
    (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (slots : ℕ)
    (table : ZK60.HonestOpen.MTable) (fs : List Block.MaskFunctional) (t : Tr) :
    maskFrom H tag U hbij slots table (maskRootOf H tag slots table) fs t =
      .ok (ZK60.HonestOpen.bMask H tag U hbij table slots fs t).1 := by
  unfold maskFrom
  simp

theorem pcsFrom_total (H : HIn → Dig) (tag : MTag) (g : CommitShape) (table : ZK60.HonestOpen.Table)
    (cs : List Block.ZClaim) (t : Tr) (hdepth : g.logN ≤ g.depth) :
    pcsFrom H tag g table (ZK60.HonestOpen.rootOf H tag g.depth table) cs t =
      .ok (ZK60.HonestOpen.bOpen H tag ⟨g.logN, 2 ^ (g.depth - g.logN), g.checks, g.checks⟩ g.depth table cs t).1 := by
  unfold pcsFrom
  have hcond : ¬ (g.depth < g.logN ∨ ZK60.HonestOpen.rootOf H tag g.depth table ≠
      ZK60.HonestOpen.rootOf H tag g.depth table) := by
    push Not
    exact ⟨hdepth, rfl⟩
  rw [ite_eq_right_iff.mpr (fun h => absurd h hcond)]
  rfl

theorem tokenFrom_total (H : HIn → Dig) (tag : MTag) (V : IncV) (endpoint : ZK60.HonestOpen.Table)
    (cs : List Block.ZClaim) (t : Tr) (hdepth : V.pub.epLogN ≤ V.ed.path) :
    tokenFrom H tag V endpoint (ZK60.HonestOpen.rootOf H tag V.ed.path endpoint) cs t =
      .ok (ZK60.HonestOpen.bOpen H tag
        ⟨V.pub.epLogN, 2 ^ (V.ed.path - V.pub.epLogN), V.ed.checks, V.ed.checks⟩ V.ed.path endpoint cs t).1 :=
  pcsFrom_total H tag (CommitShape.ofStage V.pub.epLogN V.ed) endpoint cs t hdepth

/-! ## 6. Non-vacuity and negative control -/

section NonVac

private def fxLayout : SourceLayout := ⟨1, 1, 1, 2⟩
private def fxWords : SourceWords := ⟨[Fp.zero, Fp.zero], [Fp2.zero], []⟩

private theorem fxWords_ok : SourceWordsOk fxLayout fxWords where
  dataLen := by decide
  pairsLen := by decide
  unusedLen := by decide
  dataCanon w hw := by simp [fxWords] at hw; subst hw; decide
  pairsCanon p hp := by simp [fxWords] at hp; subst hp; exact ⟨by decide, by decide⟩
  unusedCanon w hw := by simp [fxWords] at hw

/-- **Positive fixture**: `packSource_total` accepts `fxWords` under `fxLayout`. -/
theorem packSource_fx_ok : packSource fxLayout fxWords = some (packedWords fxWords) :=
  packSource_total fxLayout fxWords (by decide) (by decide) fxWords_ok

/-- **Negative control**: `commitJointSource` refuses an empty `sourcePads` list. -/
theorem commitJointSource_badPads (H : HIn → Dig) (tags : Role → MTag) (key : Dig) (nttLog : ℕ)
    (u : List Fp2) (salts : ℕ → Dig) (words : List Fp) :
    ProverTower.commitJointSource H tags (attachmentCfg key nttLog) [] u salts words = none := by
  have hbad : ProverCommit.sourceRowsOkWith (attachmentCfg key nttLog).geo.src
      (attachmentCfg key nttLog).geo.src.maskWords
      ⟨words.map Fp2.fromBase, ([] : List Fp).map Fp2.fromBase, u⟩ = false := by
    unfold ProverCommit.sourceRowsOkWith
    have hne : (0 : ℕ) ≠ shield3bOutJointGeo.src.rows * shield3bOutJointGeo.src.pads := by decide
    simp [attachmentCfg, hne]
  unfold ProverTower.commitJointSource ProverTower.commitSource ProverCommit.commitRows ProverCommit.commitRowsWith
  rw [hbad]
  rfl

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := fxLayout.used ≤ fxLayout.capacity
  honestAccepts _ := packSource fxLayout fxWords = some (packedWords fxWords)
    ∧ ProverTower.commitJointSource (fun _ => default) (fun _ => .legacy) (attachmentCfg default 21)
        [] [] (fun _ => default) [] = none

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), by show fxLayout.used ≤ fxLayout.capacity; decide, packSource_fx_ok, commitJointSource_badPads _ _ _ _ _ _ _⟩

end NonVac

end ZK60.Lib.SegmentRun.JHonest.CommitTotal
