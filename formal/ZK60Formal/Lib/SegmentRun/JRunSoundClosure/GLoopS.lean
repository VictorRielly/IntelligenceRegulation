/-
Profile J v2 (D109), D105's own-query route (3), step (b') for OUT-C (the coordinator's ruling on the reduction lane's
FINDING 28, correction 28a): **the guarded block loop of OUT-C's twin and its account with two counted positions per
block**.

The loop runs the blocks as `RepOC.jcLoopOC` does (the position tag, the frame decoded at it, the block), with a guarded
block (`GBlkS.gBlk`) that receives the operations asked so far and reports whether it ran in full; after the first
block that did not, the loop asks nothing more:

* **`gStep`**, **`gLoop`** (state: transcript, operations asked so far, alive flag);
* `gStep_mono`, **`gLoop_mono`** (the asked operations only grow);
* `trpC_ldec` (a computation none of whose queries is a link of the chain: no counted position, the position kept);
* **`gStep_trp`**, **`gLoop_trp`** (generic in the frame decoder, the position tag and the guarded block): from a
  transcript at the chain position of the asked operations, when the loop's final asked operations begin `W`, its log
  has at most `2·n` counted positions (the position tag's two peeks per block) and the transcript after it is at the
  chain position of the final asked operations;
* at S's objects (the frame decoder `decFrameOCA lrV2OC (cfg.pubAt s)`, the position tag `posOC`, S's guarded block
  `GBlkS.gBlkS` with any flags): **`gLoopS_trp`** (all component premises discharged: `PosOC.posOC_bounded`,
  `KeyFrS.decFrS_ldec_none`, `GBlkS.gBlkS_trp`).

Named premises: `hW` (the items of `W` begin the realized items) and `ho` (the loop's final asked operations begin
`W`), facts the twin's output gives by construction; none carries a conclusion. No probability bound; the constant is
untouched (`FixNXS.fixNX_le`: `26·2` of OUT-C's `56` peeks are the loop's).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at a fixture whose position tag asks two queries and whose blocks ask
nothing, one loop step over a present segment has a log of exactly two entries (`fx_step_len`), within the `2` counted
positions; failure control: it is not within `1` (`fx_step_not1`), so the per-block count is load-bearing.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.GBlkS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.GLoopS

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.B6b.TowerExec ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosCh (OkE PosC TrpC trpC_ret trpC_mono trpC_bind AtW atW_mono count_trpC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.GBlkS (gBlkS gBlkS_trp trpC_pin pfx_drop)

/-! ## 1. The guarded loop -/

section Loop

variable {L : ℕ} {Bytes : Type}
  (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
  (posC : Tr → OC (QB L) Dig Dig) (b : Dig)
  (gb : ℕ → Core × Option (List UInt8) → Tr → List Op → OC (QB L) Dig ((List Op × Tr) × Bool))
  (segs : List Bytes)

/-- **One step of the guarded loop**: while alive, block `j`'s position tag, its frame decoded at it, and the guarded
block on the operations asked so far (its operations appended, its flag kept). -/
def gStep (j : ℕ) (y : (Tr × List Op) × Bool) : OC (QB L) Dig ((Tr × List Op) × Bool) :=
  if y.2 = true then
    match segs[j + 1]? with
    | none => .ret y
    | some raw => (posC y.1.1).bind fun p => (decFC j raw b p).bind fun od =>
        match od with
        | none => .ret y
        | some d => (gb j d.1 y.1.1 y.1.2).bind fun z => .ret ((z.1.2, y.1.2 ++ z.1.1), z.2)
  else .ret y

/-- **The guarded loop** through `n` blocks. -/
def gLoop (x : (Tr × List Op) × Bool) : ℕ → OC (QB L) Dig ((Tr × List Op) × Bool)
  | 0 => .ret x
  | j + 1 => (gLoop x j).bind (gStep decFC posC b gb segs j)

variable (H : QB L → Dig)

theorem gStep_mono (j : ℕ) (y : (Tr × List Op) × Bool) :
    y.1.2 <+: ((gStep decFC posC b gb segs j y).run H).1.2 := by
  unfold gStep
  split_ifs
  · rcases segs[j + 1]? with _ | raw
    · exact List.prefix_refl _
    · dsimp only
      rw [OC.run_bind, OC.run_bind]
      rcases (decFC j raw b ((posC y.1.1).run H)).run H with _ | d
      · exact List.prefix_refl _
      · dsimp only
        rw [OC.run_bind]
        exact List.prefix_append _ _
  · exact List.prefix_refl _

theorem gLoop_mono (x : (Tr × List Op) × Bool) : ∀ n, x.1.2 <+: ((gLoop decFC posC b gb segs x n).run H).1.2
  | 0 => List.prefix_refl _
  | n + 1 => by
    show x.1.2 <+: (((gLoop decFC posC b gb segs x n).bind (gStep decFC posC b gb segs n)).run H).1.2
    rw [OC.run_bind]
    exact (gLoop_mono x n).trans (gStep_mono decFC posC b gb segs H n _)

end Loop

/-! ## 2. The account of the loop -/

section Trp

variable {L : ℕ} (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L) (H : QB L → Dig) (its : List (ItB L)) (W : List Op)

/-- **A computation none of whose queries is a link of the chain**: no counted position, the position kept. -/
theorem trpC_ldec {α : Type} (P : List (QB L × Dig)) (t : Tr) (m : ℕ) (hA : AtW key domain H W P t m)
    (A : OC (QB L) Dig α) (h : ∀ e ∈ (A.runLog H).2, (chainEncB key domain hs L hL).ldec e.1 = none) :
    TrpC (chainEncB key domain hs L hL) H its 0 (fun P' _ => AtW key domain H W P' t m) P A :=
  ⟨⟨∅, Nat.zero_le _, fun _i e hi => Or.inr (Or.inl (h e (List.mem_of_getElem? hi)))⟩, atW_mono key domain H W _ hA⟩

variable {Bytes : Type}
  (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
  (posC : Tr → OC (QB L) Dig Dig) (b : Dig)
  (gb : ℕ → Core × Option (List UInt8) → Tr → List Op → OC (QB L) Dig ((List Op × Tr) × Bool))
  (segs : List Bytes)
  (hpos : ∀ t, (posC t).Bounded 2)
  (hdec : ∀ j raw b p, ∀ e ∈ ((decFC j raw b p).runLog H).2, (chainEncB key domain hs L hL).ldec e.1 = none)
  (hgb : ∀ j fr t asked (P : List (QB L × Dig)) m, AtW key domain H W P t m →
    ((gb j fr t asked).run H).1.1 <+: W.drop m →
    TrpC (chainEncB key domain hs L hL) H its 0 (fun P' v => AtW key domain H W P' v.1.2 (m + v.1.1.length)) P
      (gb j fr t asked))
include hpos hdec hgb

/-- **ONE STEP: AT MOST TWO COUNTED POSITIONS** (the position tag's peeks). -/
theorem gStep_trp (j : ℕ) (y : (Tr × List Op) × Bool) (P : List (QB L × Dig))
    (hA : AtW key domain H W P y.1.1 y.1.2.length) (ho : ((gStep decFC posC b gb segs j y).run H).1.2 <+: W) :
    TrpC (chainEncB key domain hs L hL) H its 2 (fun P' v => AtW key domain H W P' v.1.1 v.1.2.length) P
      (gStep decFC posC b gb segs j y) := by
  unfold gStep at ho ⊢
  split_ifs at ho ⊢ with hy
  · rcases hseg : segs[j + 1]? with _ | raw
    · exact trpC_mono _ H its (Nat.zero_le 2) (fun _ _ h => h) (trpC_ret _ H its y hA)
    · rw [hseg] at ho
      dsimp only at ho ⊢
      rw [OC.run_bind, OC.run_bind] at ho
      refine trpC_mono _ H its (le_of_eq (by rw [Nat.add_zero])) (fun _ _ h => h)
        (trpC_bind _ H its (n1 := 2) (n2 := 0) _ _ (trpC_pin _ H its (count_trpC key domain hs hL H its 2 P _ (hpos _)
          (Qp := fun P' _ => AtW key domain H W P' y.1.1 y.1.2.length) (atW_mono key domain H W _ hA)))
          fun P1 p hp => ?_)
      obtain ⟨hA1, rfl⟩ := hp
      refine trpC_mono _ H its (le_of_eq (Nat.add_zero 0)) (fun _ _ h => h)
        (trpC_bind _ H its (n1 := 0) (n2 := 0) _ _ (trpC_pin _ H its (trpC_ldec key domain hs hL H its W P1 _ _ hA1 _
          (hdec j raw b _))) fun P2 od hod => ?_)
      obtain ⟨hA2, rfl⟩ := hod
      rcases hd : (decFC j raw b ((posC y.1.1).run H)).run H with _ | d
      · exact trpC_ret _ H its y hA2
      · rw [hd] at ho
        dsimp only at ho ⊢
        rw [OC.run_bind] at ho
        have ho2 : y.1.2 ++ ((gb j d.1 y.1.1 y.1.2).run H).1.1 <+: W.drop 0 := by
          rw [List.drop_zero]
          exact ho
        have ho' : ((gb j d.1 y.1.1 y.1.2).run H).1.1 <+: W.drop y.1.2.length := by
          have h := pfx_drop ho2
          rwa [Nat.zero_add] at h
        refine trpC_mono _ H its (le_of_eq (Nat.add_zero 0)) (fun _ _ h => h)
          (trpC_bind _ H its (n1 := 0) (n2 := 0) _ _ (hgb j d.1 y.1.1 y.1.2 P2 _ hA2 ho') fun P3 z hz =>
            trpC_ret _ H its _ ?_)
        show AtW key domain H W P3 z.1.2 (y.1.2 ++ z.1.1).length
        rw [List.length_append]
        exact hz
  · exact trpC_mono _ H its (Nat.zero_le 2) (fun _ _ h => h) (trpC_ret _ H its y hA)

/-- **THE GUARDED LOOP: AT MOST `2·n` COUNTED POSITIONS**: from the transcript at the chain position of the asked
operations, when the final asked operations begin `W`. -/
theorem gLoop_trp : ∀ (n : ℕ) (x : (Tr × List Op) × Bool) (P : List (QB L × Dig)),
    AtW key domain H W P x.1.1 x.1.2.length → ((gLoop decFC posC b gb segs x n).run H).1.2 <+: W →
    TrpC (chainEncB key domain hs L hL) H its (2 * n) (fun P' v => AtW key domain H W P' v.1.1 v.1.2.length) P
      (gLoop decFC posC b gb segs x n)
  | 0, x, P, hA, _ => trpC_ret _ H its x hA
  | n + 1, x, P, hA, ho => by
    have ho1 : ((gLoop decFC posC b gb segs x n).run H).1.2 <+: W := by
      have h := ho
      change (((gLoop decFC posC b gb segs x n).bind (gStep decFC posC b gb segs n)).run H).1.2 <+: W at h
      rw [OC.run_bind] at h
      exact (gStep_mono decFC posC b gb segs H n _).trans h
    refine trpC_mono _ H its (le_of_eq (by ring)) (fun _ _ h => h)
      (trpC_bind _ H its (n1 := 2 * n) (n2 := 2) _ _
        (trpC_pin _ H its (gLoop_trp n x P hA ho1)) fun P1 y hy => ?_)
    obtain ⟨hA1, rfl⟩ := hy
    refine gStep_trp key domain hs hL H its W decFC posC b gb segs hpos hdec hgb n _ P1 hA1 ?_
    have h := ho
    change (((gLoop decFC posC b gb segs x n).bind (gStep decFC posC b gb segs n)).run H).1.2 <+: W at h
    rwa [OC.run_bind] at h

end Trp

/-! ## 3. At S -/

section AtS

open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.ProtocolClassify (ClsStmt)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBAuS (decFrameOCA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC posOC_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KeyFrS (decFrS_ldec_none)

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (Lq : ℕ) (cfg : JDeployedConfigS Hdr PB Θ R)

/-- **S's guarded loop** at statement `s` (the pass's frame decoder, the position tag, S's guarded block with the flags
`f1`, `f2` read from the asked operations). -/
noncomputable def gLoopS (sJ s : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2)
    (f1 : List Op → ℕ → Core × Option (List UInt8) → Bool)
    (f2 : List Op → ℕ → Core × Option (List UInt8) → BlockSrc × List Fp2 × List Fp2 → Bool) (b : Dig)
    (segs : List (List UInt8)) (x : (Tr × List Op) × Bool) (n : ℕ) : OC (QB Lq) Dig ((Tr × List Op) × Bool) :=
  gLoop (decFrameOCA (lrV2OC (L := Lq)) (cfg.pubAt s)) posOC b
    (fun j fr t asked => gBlkS Lq cfg sJ s d0 (f1 asked j fr) (f2 asked j fr) j fr t) segs x n

/-- **S'S GUARDED LOOP: AT MOST `2·n` COUNTED POSITIONS.** -/
theorem gLoopS_trp (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
    (H : QB Lq → Dig) (its : List (ItB Lq)) (W : List Op) (hW : Exec.opItems 0 W <+: its.map Subtype.val)
    (sJ s : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (f1 : List Op → ℕ → Core × Option (List UInt8) → Bool)
    (f2 : List Op → ℕ → Core × Option (List UInt8) → BlockSrc × List Fp2 × List Fp2 → Bool) (b : Dig)
    (segs : List (List UInt8)) (n : ℕ) (x : (Tr × List Op) × Bool) (P : List (QB Lq × Dig))
    (hA : AtW cfg.key cfg.domain H W P x.1.1 x.1.2.length)
    (ho : ((gLoopS Lq cfg sJ s d0 f1 f2 b segs x n).run H).1.2 <+: W) :
    TrpC (chainEncB cfg.key cfg.domain hs Lq hL) H its (2 * n)
      (fun P' v => AtW cfg.key cfg.domain H W P' v.1.1 v.1.2.length) P (gLoopS Lq cfg sJ s d0 f1 f2 b segs x n) :=
  gLoop_trp cfg.key cfg.domain hs hL H its W (decFrameOCA (lrV2OC (L := Lq)) (cfg.pubAt s)) posOC b
    (fun j fr t asked => gBlkS Lq cfg sJ s d0 (f1 asked j fr) (f2 asked j fr) j fr t) segs (fun t => posOC_bounded t)
    (fun j raw b' p => decFrS_ldec_none Lq cfg hs hL H s j raw b' p)
    (fun j fr t _ P0 m hA0 ho0 => gBlkS_trp Lq cfg hs hL H its W hW sJ s d0 _ _ j fr P0 t m hA0 ho0)
    n x P hA ho

end AtS

/-! ## Non-vacuity -/

section NonVac

/-- The fixture's position tag: two queries. -/
def lfxPos : Tr → OC (QB 256) Dig Dig :=
  fun _ => .ask (none, ⟨[], Nat.zero_le _⟩) fun _ => .ask (none, ⟨[], Nat.zero_le _⟩) fun d => .ret d

/-- The fixture's frame decoder: nothing asked, nothing decoded. -/
def lfxDec : ℕ → Unit → Dig → Dig → OC (QB 256) Dig (Option ((Core × Option (List UInt8)) × Dig)) :=
  fun _ _ _ _ => .ret none

/-- The fixture's guarded block: nothing asked. -/
def lfxBlk : ℕ → Core × Option (List UInt8) → Tr → List Op → OC (QB 256) Dig ((List Op × Tr) × Bool) :=
  fun _ _ t _ => .ret (([], t), true)

/-- **One step over a present segment asks the position tag's two queries.** -/
theorem fx_step_len : ((gStep lfxDec lfxPos zeroDig lfxBlk [(), ()] 0 ((⟨zeroDig, 0, none⟩, []), true)).runLog
    (fun _ => zeroDig)).2.length = 2 := rfl

/-- **Failure control**: that log is not within one counted position. -/
theorem fx_step_not1 : ¬ ((gStep lfxDec lfxPos zeroDig lfxBlk [(), ()] 0 ((⟨zeroDig, 0, none⟩, []), true)).runLog
    (fun _ => zeroDig)).2.length ≤ 1 := by
  rw [fx_step_len]
  omega

/-- The component's non-vacuity (gate convention): one live step over a present segment logs exactly the two peeks,
within the step's `2` counted positions and not within `1`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List Unit
  premises segs := segs = [(), ()]
  honestAccepts segs := ((gStep lfxDec lfxPos zeroDig lfxBlk segs 0 ((⟨zeroDig, 0, none⟩, []), true)).runLog
      (fun _ => zeroDig)).2.length ≤ 2
    ∧ ¬ ((gStep lfxDec lfxPos zeroDig lfxBlk segs 0 ((⟨zeroDig, 0, none⟩, []), true)).runLog
      (fun _ => zeroDig)).2.length ≤ 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨[(), ()], rfl, le_of_eq fx_step_len, fx_step_not1⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.GLoopS
