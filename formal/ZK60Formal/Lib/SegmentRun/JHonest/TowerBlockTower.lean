/-
Honest completeness of the B6b tower, part 18: the whole block tower, J8's block input, and `TowerOkJK`.

* `rdU32_le4`, `decodeTower_encode`: the block tower's outer wire (magic, `u32` length, first opening, later rungs)
  reads back;
* `BlockGeoOkJ`, **`produceBlockTower_complete`**: on a keyed outer transcript, honest A/H commitments, block claims
  well formed and TRUE about the union, the block geometry and shaped coins, the honest block tower prover returns
  bytes, and `towerVerify` (with the executable first rung `firstBlock` and the compact decoder) accepts them with the
  prover's own ending transcript;
* `blockGeoOkJ_installed`: the geometry at the installed block configuration (closed arithmetic);
* **`blkTowerOkK_holds`**: J8's `HonestTowerInputK.BlkTowerOkK P t0 s` holds at every instance, start transcript and
  sample: the installed block opener returns bytes and `towerStep` accepts them;
* **`towerOkJK_holds`**: J8's temporary input `HonestTowerInputK.TowerOkJK P t0 s` holds (with
  `TowerJointTower.jointTowerOkK_holds`).

Perfect completeness: no probability term; neither the prover's success nor the verifier's acceptance is a premise.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.TowerBlockWire
import ZK60Formal.Lib.SegmentRun.JHonest.TowerJointTower

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JHonest.TowerBlockTower

open ZK60 ZK60.Exec ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JHonest.ProverCommit
open ZK60.Lib.SegmentRun.JHonest.ProverTower
open ZK60.Lib.SegmentRun.JHonest.TowerLater (SwitchCoinsOk TrueBatch)
open ZK60.Lib.SegmentRun.JHonest.TowerWire
open ZK60.Lib.SegmentRun.JHonest.TowerJointTower (SuffixGeoOk proveSuffix_complete switchCoins_of_J8 baseCoins_of_J8)
open ZK60.Lib.SegmentRun.JHonest.TowerBlockCol (openAH)
open ZK60.Lib.SegmentRun.JHonest.TowerFirstBlock
open ZK60.Lib.SegmentRun.JHonest.TowerBlockWire (BlockWireGeoOk blockWire_complete)
open ZK60.Lib.SegmentRun.JHonest.HonestTowerInputK (BlockClaimsWellFormed TowerClaimsTrue)
open ZK60.Lib.SegmentRun.JHonest.ProverBlockTower (unionShape produceBlockTower)

/-! ## 1. The outer wire -/

theorem rdU32_le4 (n : ℕ) (hn : n < 2 ^ 32) (r : List UInt8) : rdU32 (leBytes 4 n ++ r) = some (n, r) := by
  unfold rdU32
  have h := rdTake_app (leBytes 4 n) r
  rw [leBytes_length] at h
  rw [h]
  simp only [Option.map_some, leNat_leBytes]
  rw [Nat.mod_eq_of_lt (by simpa using hn)]

theorem towerMagic_length : towerMagic.length = 8 := by decide +kernel

/-- **The block tower's outer wire round trip.** -/
theorem decodeTower_encode {FP : Type} (L : LaterGeo) (hd : L.w2.codeLog ≤ 64 ∧ L.w3.codeLog ≤ 64 ∧ L.w4.codeLog ≤ 64)
    (fdec : List UInt8 → Option FP) (b : List UInt8) (hb : b.length < 2 ^ 32) (fp : FP) (hf : fdec b = some fp)
    (tail : LaterTail) (ht : TailOk L tail) :
    decodeTower L fdec (towerMagic ++ leBytes 4 b.length ++ b ++ encodeSuffix tail) = some (fp, tail) := by
  have h1 := rdTake_app towerMagic (leBytes 4 b.length ++ (b ++ encodeSuffix tail))
  rw [towerMagic_length] at h1
  unfold decodeTower
  rw [List.append_assoc, List.append_assoc, h1]
  dsimp only
  rw [if_pos rfl, rdU32_le4 _ hb]
  dsimp only
  rw [rdTake_app b (encodeSuffix tail)]
  dsimp only
  rw [hf]
  dsimp only
  rw [← List.append_nil (encodeSuffix tail), rdTail_enc L hd tail ht []]

/-! ## 2. The whole block tower -/

/-- **The public geometry of the block tower.** -/
structure BlockGeoOkJ (G : FirstGeo) (later : LaterGeo) (nttLog limA limH : ℕ) : Prop where
  first : BlockFirstGeoOk G nttLog
  wire : BlockWireGeoOk G limA limH
  suf : SuffixGeoOk nttLog later
  w2 : later.w2 = G.w2

/-- **The block tower is complete.** -/
theorem produceBlockTower_complete (H : HIn → Dig) (tags : Role → MTag) (G : FirstGeo) (later : LaterGeo)
    (kOpen : Dig) (nttLog limA limH : ℕ) (GO : BlockGeoOkJ G later nttLog limA limH)
    (ca ch : Committed) (sa sh : ℕ → Dig)
    (hca : commitRowsWith H tags G.a G.a.maskWords ca.source sa = some ca.oracle)
    (hch : commitRowsWith H tags G.h G.uWords ch.source sh = some ch.oracle)
    (claims : BlockSrc) (W : BlockClaimsWellFormed G claims (claims.a.map Prod.snd) (claims.h.map Prod.snd))
    (TA : TowerClaimsTrue (unionShape G) (ca.source.data ++ ch.source.data) 0 claims.a)
    (TH : TowerClaimsTrue (unionShape G) (ca.source.data ++ ch.source.data) G.a.rows claims.h)
    (coins : TowerCoins) (C1 : SwitchCoinsOk ⟨unionShape G, G.w2⟩ coins.firstSwitch)
    (C2 : SwitchCoinsOk ⟨later.w2, later.w3⟩ coins.secondSwitch)
    (C3 : SwitchCoinsOk ⟨later.w3, later.w4⟩ coins.thirdSwitch)
    (CB : TowerBase.BaseCoinsOk later.w4 coins.base) (outer : Tr) (hk : outer.key.isSome = true) :
    ∃ bytes e, produceBlockTower H tags G ⟨later, true, kOpen, nttLog⟩ ca ch claims outer coins = some (bytes, e) ∧
      towerVerify H tags ⟨later, true, kOpen, nttLog⟩
        (firstBlock H tags G kOpen nttLog true claims (BlockFirstWire.decode H tags G)) outer ca.oracle.root
        ch.oracle.root (claims.a.map Prod.snd) (claims.h.map Prod.snd) bytes = some e := by
  obtain ⟨trial, parent, ws, tgt, ts, coeff, fp, fold, w2src, w2, pos, t3, cols, b2, hUW, hbind, hcb, hiw, hpf, hpack,
    hCS, hidx, hoa, hfj, hc2, B2⟩ :=
    blockFirst_complete H tags G later kOpen nttLog GO.first ca ch sa sh hca hch claims W TA TH coins.firstSwitch C1
      outer hk
  rw [← GO.w2] at hc2 B2
  obtain ⟨tail, ending, hsuf, hchain, htail⟩ :=
    proveSuffix_complete H tags nttLog later GO.suf w2 coins.firstSwitch.salts b2 coins C2 C3 CB hc2 B2
  -- the rung's shapes
  obtain ⟨-, tgt', ts', -, hk', -, hmC, eps, t1, -, -, point, ptarget, t2, c', hfr, -⟩ :=
    (firstBlockReplay_eq_some_iff H tags G kOpen nttLog true claims _ ws _ _ _ _).mp hfj
  have hrC := foldRounds_canon H _ _ _ _ _ _ hfr
  obtain ⟨pos', t3', h', hl', hlt', -⟩ := TowerTotal.challengeIndices_pow2_total H
    (fold.tr.absorb H (ascii "b6b-bind-w2-before-old-positions") w2.oracle.root.toList) G.a.checks G.a.codeLog
  have h'' : (fold.tr.absorb H (ascii "b6b-bind-w2-before-old-positions") w2.oracle.root.toList).challengeIndices H
      G.a.checks G.a.domain = some (pos', t3') := h'
  rw [hidx] at h''
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h'')
  -- the wire
  obtain ⟨b, henc, hblen, hdec⟩ := blockWire_complete H tags G limA limH GO.wire ca ch sa sh _ _ hca hch pos hl' hlt'
    cols hoa w2.oracle.root fp hmC hrC hk'
  have hdt := decodeTower_encode later GO.suf.cl (BlockFirstWire.decode H tags G ca.oracle.root ch.oracle.root) b hblen
    ⟨w2.oracle.root, fp, cols⟩ hdec tail htail
  have hver : towerVerify H tags ⟨later, true, kOpen, nttLog⟩
      (firstBlock H tags G kOpen nttLog true claims (BlockFirstWire.decode H tags G)) outer ca.oracle.root
      ch.oracle.root (claims.a.map Prod.snd) (claims.h.map Prod.snd)
      (towerMagic ++ leBytes 4 b.length ++ b ++ encodeSuffix tail) = some (absorbTerminal H trial ending) :=
    (towerVerify_ok_iff H tags _ _ _ _ _ _ _ _ _).mpr ⟨_, tail, trial, parent, ws, b2, ending, hdt, hbind, hfj,
      hchain, rfl⟩
  refine ⟨_, _, ?_, hver⟩
  have hshA := (TowerColumn.commitRowsWith_rows H tags G.a _ _ _ _ hca).2
  have hshH := (TowerColumn.commitRowsWith_rows H tags G.h _ _ _ _ hch).2
  obtain ⟨Wa, Wh, Wau, -⟩ := W
  have hg1 : (guard (ca.oracle.shape = G.a ∧ ch.oracle.shape = G.h ∧ later.w2 = G.w2 ∧ claims.auditOk = true) :
      Option Unit) = some () := by
    rw [guard, if_pos ⟨hshA, hshH, GO.w2, Wau⟩]; rfl
  have hg2 : (guard (claims.a ≠ [] ∧ claims.h ≠ []) : Option Unit) = some () := by
    rw [guard, if_pos ⟨Wa, Wh⟩]; rfl
  have hg3 : (guard (b.length < 2 ^ 32) : Option Unit) = some () := by
    rw [guard, if_pos hblen]; rfl
  have hpf' : ProverFold.proveMaskedFold H (unionShape G) coeff (ca.source.data ++ ch.source.data)
      (ca.source.pads ++ ch.source.pads) (List.take G.uWords ch.source.u) (fun sum =>
        (drawField H (firstStartT H G (firstT0 H kOpen G (context H kOpen later parent)) ca.oracle.root ch.oracle.root
          tgt sum) true).bind fun a => Option.bind (guard (canon a.1 = true) : Option Unit) fun _ =>
          some (a.1, sum.add (a.1.mul tgt), a.2))
      = some (fp, fold) := hpf
  have hoa' : List.mapM (fun position => (opening ca.oracle position).bind fun ac =>
      (opening ch.oracle position).bind fun hc => some ({ pos := position, a := ac, h := hc } : OldCol)) pos =
      some cols := hoa
  unfold produceBlockTower
  simp only [Option.bind_eq_bind]
  rw [hg1]
  simp only [Option.bind_some]
  rw [hg2]
  simp only [Option.bind_some]
  rw [hUW]
  simp only [Option.bind_some]
  rw [hbind]
  simp only [Option.bind_some]
  rw [hcb]
  simp only [Option.bind_some]
  rw [hiw]
  simp only [Option.bind_some]
  rw [hpf']
  simp only [Option.bind_some]
  rw [hpack]
  simp only [Option.bind_some]
  rw [hCS]
  simp only [Option.bind_some]
  rw [hidx]
  simp only [Option.bind_some]
  rw [hoa']
  simp only [Option.bind_some]
  rw [hfj]
  simp only [Option.bind_some]
  rw [hsuf]
  simp only [Option.bind_some]
  rw [henc]
  simp only [Option.bind_some]
  rw [hg3]
  simp only [Option.bind_some]
  rw [hver]
  rfl

/-! ## 3. The geometry at J -/

/-- A's retained-frontier limit at J. -/
def limAJ : ℕ := ZK60.J.Blk.shpAV2.checks * (8 + (ZK60.J.Blk.shpAV2.lanes * 8 + 32) + 32 * ZK60.J.Blk.shpAV2.codeLog)

/-- H's retained-frontier limit at J. -/
def limHJ : ℕ := ZK60.J.Blk.shpHV2.checks * (8 + (ZK60.J.Blk.shpHV2.lanes * 8 + 32) + 32 * ZK60.J.Blk.shpHV2.codeLog)

/-- **The block tower's geometry holds at the installed block configuration** (closed arithmetic). -/
theorem blockGeoOkJ_installed (key : Dig) :
    BlockGeoOkJ (TowerBackend.blockFirstGeometry key 21) ZK60.J.Blk.laterV2 21 limAJ limHJ := by
  refine ⟨blockFirstGeoOk_installed key, ?_, ?_, rfl⟩
  · show BlockWireGeoOk ⟨ZK60.J.Blk.shpAV2, ZK60.J.Blk.shpHV2, ZK60.J.Blk.laterV2.w2⟩ limAJ limHJ
    refine ⟨(blockFirstGeoOk_installed key).ah, rfl, rfl, by decide, by decide⟩
  · refine ⟨⟨Or.inl rfl, Or.inl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ⟨Or.inr rfl, Or.inr rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, ?_⟩
    all_goals decide

/-! ## 4. J8's block input -/

open ZK60.J ZK60.J.Blk ZK60.J.Run JRunInterface
open ZK60.Exec.Block
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base
open ZK60.Lib.SegmentRun.JHonest.HonestTowerInputK (BlkTowerOkK TowerOkJK blockGeoJ blockSourceA blockSourceH
  TowerCoinsOk)
open private commitA commitH from ZK60Formal.Lib.SegmentRun.JHonest.NativeWiring

theorem commitA_rows (P : NativeWiring.ShieldInstance) (ms : NativeWiring.NativeBlockSample) (ca : Committed)
    (h : commitA (NativeWiring.shieldConfig P) ms = some ca) :
    ∃ sa, commitRowsWith P.H P.towerTags (blockGeoJ P).a (blockGeoJ P).a.maskWords ca.source sa = some ca.oracle := by
  unfold commitA at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨data, -, h⟩ := h
  unfold ProverBlockTower.commitA commitSource commitRows at h
  obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨_, ho⟩

theorem commitH_rows (P : NativeWiring.ShieldInstance) (ms : NativeWiring.NativeBlockSample) (bga : Fp2 × Fp2 × Fp2)
    (ch : Committed) (h : commitH (NativeWiring.shieldConfig P) ms bga = some ch) :
    ∃ sh, commitRowsWith P.H P.towerTags (blockGeoJ P).h (blockGeoJ P).uWords ch.source sh = some ch.oracle := by
  unfold commitH at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨data, -, h⟩ := h
  unfold ProverBlockTower.commitH at h
  obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨_, ho⟩

/-- What `openingInput` returning means: the balance split, its check, the source evaluation, the value lists. -/
theorem openingInput_ok {SrcC : Type} (eval : List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option SrcC)
    (csA csH : List Block.ZClaim) (src : SrcC) (va vh : List Fp2)
    (h : OwnedBlock.openingInput eval csA csH = .ok (src, va, vh)) :
    ∃ hs bal, splitLast csH = some (hs, bal) ∧ balanceOk bal = true ∧ eval csA hs bal = some src ∧
      va = csA.map Block.ZClaim.value ∧ vh = hs.map Block.ZClaim.value ++ [Fp2.zero] := by
  unfold OwnedBlock.openingInput at h
  rcases hs : splitLast csH with _ | ⟨hs', bal⟩
  · rw [hs] at h
    simp [Bind.bind, Except.bind] at h
  rw [hs] at h
  simp only [Bind.bind, Except.bind] at h
  by_cases hb : balanceOk bal = true
  · rw [hb] at h
    rcases he : eval csA hs' bal with _ | src'
    · simp [he] at h
    · rw [he] at h
      simp only [Bool.not_true, Bool.false_eq_true, if_false, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨hs', bal, rfl, hb, he, rfl, rfl⟩
  · simp [hb] at h

/-- **J8's `BlkTowerOkK` holds** at every shield instance, start transcript and sample: from `BlkTowerOkK`'s own
hypotheses (the honest A/H commitments, block claims well formed and true about their union, J8's coin shapes, a keyed
transcript) and the closed geometry at J, the installed block tower opener returns bytes and `towerStep` accepts
them. -/
theorem blkTowerOkK_holds (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample) :
    BlkTowerOkK P t0 s := by
  intro k trIn pairs census _ _ _ _ _ v ro skim trAbs bga core cur0 slots cur1 _ csA csH src va vh hin ca ch hA hH
    TA TH W hC afterMask hk
  have hA' : commitA (NativeWiring.shieldConfig P) (s.middle k) = some ca := hA
  have hH' : commitH (NativeWiring.shieldConfig P) (s.middle k) bga = some ch := hH
  obtain ⟨sa, hca⟩ := commitA_rows P _ ca hA'
  obtain ⟨sh, hch⟩ := commitH_rows P _ bga ch hH'
  obtain ⟨hs, bal, hsplit, hbal, hev, hva, hvh⟩ := openingInput_ok _ _ _ _ _ _ hin
  have hWva : src.a.map Prod.snd = va := W.2.2.2.1
  have hWvh : src.h.map Prod.snd = vh := W.2.2.2.2.1
  subst hWva hWvh
  obtain ⟨c1, c2, c3, cb⟩ := hC
  have GO := blockGeoOkJ_installed P.blockKey
  have c1' : SwitchCoinsOk ⟨unionShape (blockGeoJ P), (blockGeoJ P).w2⟩ (s.middle k).tower.firstSwitch :=
    switchCoins_of_J8 _ _ _ _ rfl c1
  have c2' : SwitchCoinsOk ⟨laterV2.w2, laterV2.w3⟩ (s.middle k).tower.secondSwitch :=
    switchCoins_of_J8 _ _ _ _ rfl c2
  have c3' : SwitchCoinsOk ⟨laterV2.w3, laterV2.w4⟩ (s.middle k).tower.thirdSwitch :=
    switchCoins_of_J8 _ _ _ _ rfl c3
  obtain ⟨bytes, e, hprod, hver⟩ := produceBlockTower_complete P.H P.towerTags (blockGeoJ P) laterV2 P.blockKey 21
    limAJ limHJ GO ca ch sa sh hca hch src W TA TH (s.middle k).tower c1' c2' c3' (baseCoins_of_J8 _ _ cb) afterMask hk
  have hra : core.aRoot = ca.oracle.root := by
    show ((commitA (NativeWiring.shieldConfig P) (s.middle k)).map (fun r => r.oracle.root)).getD P.blockKey = _
    rw [hA']
    rfl
  have hrh : core.hRoot = ch.oracle.root := by
    show ((commitH (NativeWiring.shieldConfig P) (s.middle k) bga).map (fun r => r.oracle.root)).getD P.blockKey = _
    rw [hH']
    rfl
  refine ⟨bytes, e, ?_, ?_⟩
  · show (TowerBackend.blockOpeners P.H P.towerTags P.blockKey 21 (fun bga => do
        let ca ← commitA (NativeWiring.shieldConfig P) (s.middle k)
        let ch ← commitH (NativeWiring.shieldConfig P) (s.middle k) bga
        some ⟨ca, ch⟩) _ (s.middle k).tower).tower bga core.aRoot core.hRoot src (src.a.map Prod.snd) (src.h.map Prod.snd) afterMask =
        .ok bytes
    unfold TowerBackend.blockOpeners
    simp only [hA', hH', Option.bind_eq_bind, Option.bind_some, hra, hrh, ne_eq, not_true_eq_false, or_self,
      if_false, Bind.bind, Except.bind, Pure.pure, Except.pure]
    have hprod' : ProverBlockTower.produceBlockTower P.H P.towerTags (TowerBackend.blockFirstGeometry P.blockKey 21)
        (jCfgV2 P.blockKey 21) ca ch src afterMask (s.middle k).tower = some (bytes, e) := hprod
    rw [hprod']
  · rw [hra, hrh]
    unfold towerStep
    simp only [Option.bind_eq_bind, hsplit, Option.bind_some, hbal, guard, if_true, Option.pure_def]
    show (v.srcEval csA hs bal).bind _ = _
    rw [hev]
    simp only [Option.bind_some]
    rw [← hva, ← hvh]
    exact hver

/-- **`hTowerOk` is discharged**: J8's temporary input `TowerOkJK P t0 s` holds at every shield instance, start
transcript and sample. -/
theorem towerOkJK_holds (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample) :
    TowerOkJK P t0 s :=
  ⟨blkTowerOkK_holds P t0 s, TowerJointTower.jointTowerOkK_holds P t0 s⟩

/-! ## 5. Non-vacuity: the installed block tower geometry -/

/-- Non-vacuity: the installed block tower geometry at `(zero key, nttLog 21)`; failure control: past the NTT bound
(`nttLog = 0`) the geometry check fails. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Dig × ℕ
  premises p := p = (List.Vector.replicate 32 0, 21)
  honestAccepts p := BlockGeoOkJ (TowerBackend.blockFirstGeometry p.1 p.2) ZK60.J.Blk.laterV2 p.2 limAJ limHJ ∧
    ¬ BlockGeoOkJ (TowerBackend.blockFirstGeometry p.1 p.2) ZK60.J.Blk.laterV2 0 limAJ limHJ

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨_, rfl, blockGeoOkJ_installed _, fun h => absurd h.first.ntt ?_⟩
  show ¬ ZK60.J.Blk.shpAV2.codeLog ≤ 0
  decide

end ZK60.Lib.SegmentRun.JHonest.TowerBlockTower
