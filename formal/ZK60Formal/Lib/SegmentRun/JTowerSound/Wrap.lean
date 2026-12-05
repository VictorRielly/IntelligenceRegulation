/-
D102 step 7, lane J7 tower soundness, bridge B4 (D63, profile J `w16b6j-dev-v1`), record item 3 (f), session 11
(Neon ruling 2026-12-05T04:31:30Z: the wrapper replays the verifier by queries, its queries added to `q`):
**the wrapper prover**, from the block prover `A` (output `out : JOut`) to J's head program's output `JHd`
(`SegJ.lean`).

The head program `segsJ` reads values the chain cannot carry: the bind's values `va`, `vh` and the source claims
`src` (from the slot loop, which depends on the slot challenges), the three new transcripts' states before their
parent absorbs (`prevA`, `prevC`, `prevF`) and the decoded rung (the multiproof expansion queries the oracle). The
wrapper runs `A`, then computes them by oracle computations whose runs are the executable's values:

* `wrapG`: the generic wrapper, given an oracle computation `srcOC` of the source part (from the transcript after the
  header) and `rungOC` of the decoded rung; the header transcript by `jcNewOC` and `jcOpsN hdrLen` (capped at the
  header length `hdrLen`); `prevA` by two queries (`new_tagged("b6b-source-bat-outer-anchor", K_open)`, the profile
  key's absorb), `prevC` and `prevF` by one each;
* `jhdG`, **`wrapG_run`**: its run at `G` is `jhdG G (A.run G)` (the same values with every oracle computation run),
  when the header has at most `hdrLen` operations;
* `wrapB`, **`wrapG_bounded`**: at most `q + (1 + hdrLen + qs + 4 + qr)` queries (**query count stated**: `1` for the
  block transcript, `hdrLen` for the header, `qs` for the source part, `4` for the three `prev` digests, `qr` for the
  rung);
* **the installed instance**: `srcI` (the closure lane's `jcSrcOC`, budget `16 + jcSlotsB (J j).P 0 (nB j)`,
  `srcI_bounded`), `rungI` (`jcDecTowerOC` at the first rung's decode `F.dec`, budget `F.qd`; `rungI_run`: its run is
  the decoded rung of `decodeTower` at `(F.fH (liftH G) src).decode`), `wrapJ := wrapG … srcI rungI`,
  **`wrapJ_bounded`** (`q + (1 + hdrLen + (16 + jcSlotsB (J j).P 0 (nB j)) + 4 + F.qd)`).

No probability bound. Witness `nonVacuity`: at `L = 256`, the prover answering a fixed output with no query and
oracle-free source and rung parts, the wrapper is within its budget `5` (`hdrLen = 0`) and NOT within `0` (the block
transcript's query is asked).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.SegJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTower

open ZK60.Sound
open ZK60.Exec
open ZK60.B6b.TowerExec (BlockSrc FirstRungP LaterGeo decodeTower firstOpeningProfile)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcNewOC jcOpsN jcNewOC_run jcNewOC_bounded jcOpsN_run
  jcOpsN_bounded)

section Wrap

variable {L : ℕ}

/-- The anchor's state before its parent absorb: `new_tagged("b6b-source-bat-outer-anchor", K_open)` absorbs the
profile key (`bindBlock`). -/
def anchorPre (H : HIn → Dig) (kOpen pk : Dig) : Tr :=
  (Tr.newTagged H (ascii "b6b-source-bat-outer-anchor") kOpen).absorb H (ascii "b6b-outer-profile-key") pk.toList

/-- **The generic wrapper prover**: run `A`, then the block transcript and the header (`hdrLen` operations at most),
the source part `srcOC` from the header's transcript, the anchor's pre-state (two queries), the context's and the
first rung's new transcripts (one query each), the decoded rung `rungOC`. -/
def wrapG (A : OC (QB L) Dig ZK60.J.Blk.JOut) (domain : List UInt8) (key : Option Dig) (hdrLen : ℕ) (kOpen pk : Dig)
    (srcOC : ZK60.J.Blk.JOut → Tr → OC (QB L) Dig (BlockSrc × List Fp2 × List Fp2))
    (rungOC : BlockSrc → ZK60.J.Blk.JOut → OC (QB L) Dig FirstRungP) : OC (QB L) Dig JHd :=
  A.bind fun out =>
    (jcNewOC domain key).bind fun t0 =>
      (jcOpsN hdrLen t0 out.1.1).bind fun t1 =>
        (srcOC out t1).bind fun sv =>
          (jcNewOC (ascii "b6b-source-bat-outer-anchor") (some kOpen)).bind fun tA =>
            (jcOpsN 1 tA [Op.absorb (ascii "b6b-outer-profile-key") pk.toList]).bind fun tA' =>
              (jcNewOC (ascii "b6b-native-tower-plan") (some kOpen)).bind fun tC =>
                (jcNewOC (ascii firstOpeningProfile) (some kOpen)).bind fun tF =>
                  (rungOC sv.1 out).bind fun rg =>
                    .ret ⟨out, out.2.aRoot, out.2.hRoot, sv.2.1, sv.2.2, tA'.state, tC.state, tF.state, sv.1, rg⟩

/-- **The wrapper's output at the oracle `G`**, from the block prover's output `out`. -/
def jhdG (domain : List UInt8) (key : Option Dig) (kOpen pk : Dig)
    (srcOC : ZK60.J.Blk.JOut → Tr → OC (QB L) Dig (BlockSrc × List Fp2 × List Fp2))
    (rungOC : BlockSrc → ZK60.J.Blk.JOut → OC (QB L) Dig FirstRungP) (G : QB L → Dig) (out : ZK60.J.Blk.JOut) :
    JHd :=
  ⟨out, out.2.aRoot, out.2.hRoot,
    ((srcOC out (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) out.1.1)).run G).2.1,
    ((srcOC out (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) out.1.1)).run G).2.2,
    (anchorPre (liftH G) kOpen pk).state,
    (Tr.newTagged (liftH G) (ascii "b6b-native-tower-plan") kOpen).state,
    (Tr.newTagged (liftH G) (ascii firstOpeningProfile) kOpen).state,
    ((srcOC out (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) out.1.1)).run G).1,
    (rungOC ((srcOC out (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) out.1.1)).run G).1 out).run G⟩

/-- **The wrapper's run**: `jhdG` at the block prover's output, when the header has at most `hdrLen` operations. -/
theorem wrapG_run (A : OC (QB L) Dig ZK60.J.Blk.JOut) (domain : List UInt8) (key : Option Dig) (hdrLen : ℕ)
    (kOpen pk : Dig) (srcOC : ZK60.J.Blk.JOut → Tr → OC (QB L) Dig (BlockSrc × List Fp2 × List Fp2))
    (rungOC : BlockSrc → ZK60.J.Blk.JOut → OC (QB L) Dig FirstRungP) (G : QB L → Dig)
    (hl : (A.run G).1.1.length ≤ hdrLen) :
    (wrapG A domain key hdrLen kOpen pk srcOC rungOC).run G = jhdG domain key kOpen pk srcOC rungOC G (A.run G) := by
  unfold wrapG
  simp only [OC.run_bind, jcNewOC_run]
  rw [jcOpsN_run G hdrLen _ _ hl, jcOpsN_run G 1 _ _ (le_refl _)]
  rfl

/-- **The wrapper's query count** beyond `A`'s: `1` (block transcript) `+ hdrLen` (header) `+ qs` (source part)
`+ 4` (the three `prev` digests) `+ qr` (rung). -/
def wrapB (hdrLen qs qr : ℕ) : ℕ := 1 + hdrLen + qs + 4 + qr

/-- **The wrapper asks at most `q + wrapB hdrLen qs qr` queries.** -/
theorem wrapG_bounded (A : OC (QB L) Dig ZK60.J.Blk.JOut) (q : ℕ) (hA : A.Bounded q) (domain : List UInt8)
    (key : Option Dig) (hdrLen : ℕ) (kOpen pk : Dig)
    (srcOC : ZK60.J.Blk.JOut → Tr → OC (QB L) Dig (BlockSrc × List Fp2 × List Fp2)) (qs : ℕ)
    (hs : ∀ out t, (srcOC out t).Bounded qs) (rungOC : BlockSrc → ZK60.J.Blk.JOut → OC (QB L) Dig FirstRungP)
    (qr : ℕ) (hr : ∀ sc out, (rungOC sc out).Bounded qr) :
    (wrapG A domain key hdrLen kOpen pk srcOC rungOC).Bounded (q + wrapB hdrLen qs qr) := by
  have h : (wrapG A domain key hdrLen kOpen pk srcOC rungOC).Bounded
      (q + (1 + (hdrLen + (qs + (1 + (1 + (1 + (1 + (qr + 0))))))))) := by
    unfold wrapG
    exact OC.Bounded.bind hA fun out =>
      OC.Bounded.bind (jcNewOC_bounded domain key) fun t0 =>
        OC.Bounded.bind (jcOpsN_bounded hdrLen t0 out.1.1) fun t1 =>
          OC.Bounded.bind (hs out t1) fun sv =>
            OC.Bounded.bind (jcNewOC_bounded _ _) fun tA =>
              OC.Bounded.bind (jcOpsN_bounded 1 tA _) fun tA' =>
                OC.Bounded.bind (jcNewOC_bounded _ _) fun tC =>
                  OC.Bounded.bind (jcNewOC_bounded _ _) fun tF =>
                    OC.Bounded.bind (hr sv.1 out) fun rg =>
                      (trivial : OC.Bounded (OC.ret (_ : JHd) : OC (QB L) Dig JHd) 0)
  exact h.mono (by unfold wrapB; omega)

/-! ### The installed source part and rung -/

variable {FP : Type}

/-- **The installed source part**: the closure lane's `jcSrcOC` on block `j`'s frame (the core and the tower bytes). -/
def srcI (Js : ℕ → ZK60.J.Blk.JParams BlockSrc FP) (nB : ℕ → ℕ) (d0 : BlockSrc × List Fp2 × List Fp2) (j : ℕ)
    (out : ZK60.J.Blk.JOut) (t : Tr) : OC (QB L) Dig (BlockSrc × List Fp2 × List Fp2) :=
  ZK60.Lib.SegmentRun.JRunSoundClosure.SrcRep.jcSrcOC Js nB d0 j (out.2, out.1.2) t

theorem srcI_bounded (Js : ℕ → ZK60.J.Blk.JParams BlockSrc FP) (nB : ℕ → ℕ) (d0 : BlockSrc × List Fp2 × List Fp2)
    (j : ℕ) (out : ZK60.J.Blk.JOut) (t : Tr) :
    (srcI (L := L) Js nB d0 j out t).Bounded
      (16 + ZK60.Lib.SegmentRun.JRunSoundClosure.SrcRep.jcSlotsB (Js j).P 0 (nB j)) :=
  ZK60.Lib.SegmentRun.JRunSoundClosure.SrcRep.jcSrcOC_bounded Js nB d0 j _ t

open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base (FirstOC jcDecTowerOC jcDecTowerOC_run jcDecTowerOC_bounded)

/-- **The installed rung**: the tower wire's decode with the first rung's decode asked (`jcDecTowerOC` at `F.dec`), its
first part, `rung0` on a refusal. -/
def rungI (F : FirstOC L BlockSrc FirstRungP) (Gm : LaterGeo) (rung0 : FirstRungP) (sc : BlockSrc)
    (out : ZK60.J.Blk.JOut) : OC (QB L) Dig FirstRungP :=
  (jcDecTowerOC Gm (F.dec sc out.2.aRoot out.2.hRoot) (out.1.2.getD [])).bind fun dr =>
    .ret ((dr.map Prod.fst).getD rung0)

/-- **The installed rung's run** is the first part of `decodeTower` at the first rung's decode under `liftH G`. -/
theorem rungI_run (F : FirstOC L BlockSrc FirstRungP) (Gm : LaterGeo) (rung0 : FirstRungP) (sc : BlockSrc)
    (out : ZK60.J.Blk.JOut) (G : QB L → Dig) :
    (rungI F Gm rung0 sc out).run G
      = ((decodeTower Gm ((F.fH (liftH G) sc).decode out.2.aRoot out.2.hRoot) (out.1.2.getD [])).map
          Prod.fst).getD rung0 := by
  unfold rungI
  rw [OC.run_bind, jcDecTowerOC_run, F.dec_fun]
  rfl

theorem rungI_bounded (F : FirstOC L BlockSrc FirstRungP) (Gm : LaterGeo) (rung0 : FirstRungP) (sc : BlockSrc)
    (out : ZK60.J.Blk.JOut) : (rungI F Gm rung0 sc out).Bounded F.qd := by
  have h := OC.Bounded.bind
    (k := fun dr => (OC.ret ((dr.map Prod.fst).getD rung0) : OC (QB L) Dig FirstRungP)) (q := 0)
    (jcDecTowerOC_bounded Gm (F.dec sc out.2.aRoot out.2.hRoot) F.qd (fun x => F.dec_bd sc _ _ x) (out.1.2.getD []))
    (fun _ => trivial)
  unfold rungI
  rw [Nat.add_zero] at h
  exact h

/-- **J's installed wrapper prover**: `wrapG` at the installed source part and rung. -/
def wrapJ (A : OC (QB L) Dig ZK60.J.Blk.JOut) (domain : List UInt8) (key : Option Dig) (hdrLen : ℕ) (kOpen pk : Dig)
    (Js : ℕ → ZK60.J.Blk.JParams BlockSrc FP) (nB : ℕ → ℕ) (d0 : BlockSrc × List Fp2 × List Fp2) (j : ℕ)
    (F : FirstOC L BlockSrc FirstRungP) (Gm : LaterGeo) (rung0 : FirstRungP) : OC (QB L) Dig JHd :=
  wrapG A domain key hdrLen kOpen pk (srcI Js nB d0 j) (rungI F Gm rung0)

/-- **J's installed wrapper asks at most `q + (1 + hdrLen + (16 + jcSlotsB (J j).P 0 (nB j)) + 4 + F.qd)` queries.** -/
theorem wrapJ_bounded (A : OC (QB L) Dig ZK60.J.Blk.JOut) (q : ℕ) (hA : A.Bounded q) (domain : List UInt8)
    (key : Option Dig) (hdrLen : ℕ) (kOpen pk : Dig) (Js : ℕ → ZK60.J.Blk.JParams BlockSrc FP) (nB : ℕ → ℕ)
    (d0 : BlockSrc × List Fp2 × List Fp2) (j : ℕ) (F : FirstOC L BlockSrc FirstRungP) (Gm : LaterGeo)
    (rung0 : FirstRungP) :
    (wrapJ A domain key hdrLen kOpen pk Js nB d0 j F Gm rung0).Bounded
      (q + wrapB hdrLen (16 + ZK60.Lib.SegmentRun.JRunSoundClosure.SrcRep.jcSlotsB (Js j).P 0 (nB j)) F.qd) :=
  wrapG_bounded A q hA domain key hdrLen kOpen pk _ _ (srcI_bounded Js nB d0 j) _ _ (rungI_bounded F Gm rung0)

/-- **J's installed wrapper's run**: `jhdG` at the installed parts, its rung `rungI_run`'s. -/
theorem wrapJ_run (A : OC (QB L) Dig ZK60.J.Blk.JOut) (domain : List UInt8) (key : Option Dig) (hdrLen : ℕ)
    (kOpen pk : Dig) (Js : ℕ → ZK60.J.Blk.JParams BlockSrc FP) (nB : ℕ → ℕ) (d0 : BlockSrc × List Fp2 × List Fp2)
    (j : ℕ) (F : FirstOC L BlockSrc FirstRungP) (Gm : LaterGeo) (rung0 : FirstRungP) (G : QB L → Dig)
    (hl : (A.run G).1.1.length ≤ hdrLen) :
    (wrapJ A domain key hdrLen kOpen pk Js nB d0 j F Gm rung0).run G
      = jhdG domain key kOpen pk (srcI Js nB d0 j) (rungI F Gm rung0) G (A.run G) :=
  wrapG_run A domain key hdrLen kOpen pk _ _ G hl

end Wrap

end ZK60.Lib.SegmentRun.JTower

namespace ZK60.Lib.SegmentRun.JTowerSound.Wrap

open ZK60.Sound ZK60.Exec ZK60.Lib.SegmentRun.JTower
open ZK60.B6b.TowerExec (BlockSrc FirstRungP)

/-- The fixture's block prover: the output of `SegJ`'s fixture (`nvO.jo`, empty header), no query. -/
def nvWA : OC (QB 256) Dig ZK60.J.Blk.JOut := .ret SegJ.nvO.jo

/-- The fixture's oracle-free source part and rung. -/
def nvWSrc (_ : ZK60.J.Blk.JOut) (_ : Tr) : OC (QB 256) Dig (BlockSrc × List Fp2 × List Fp2) :=
  .ret (SegJ.nvO.src, [], [])

def nvWRung (_ : BlockSrc) (_ : ZK60.J.Blk.JOut) : OC (QB 256) Dig FirstRungP := .ret SegJ.nvO.rung

/-- The component's non-vacuity (gate convention): at `L = 256` with the fixture's prover (no query, empty header) and
oracle-free source and rung parts, the wrapper is within its stated budget `0 + wrapB 0 0 0 = 5` (premise: the prover
is within `0`), and it is NOT within `0` queries: the block transcript's query (`startMsg []`, 8 bytes) is asked. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := nvWA.Bounded 0
  honestAccepts _ := (wrapG nvWA [] none 0 zeroDig zeroDig nvWSrc nvWRung).Bounded (0 + wrapB 0 0 0)
    ∧ ¬ (wrapG nvWA [] none 0 zeroDig zeroDig nvWSrc nvWRung).Bounded 0

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨(), trivial, wrapG_bounded nvWA 0 trivial [] none 0 zeroDig zeroDig nvWSrc 0 (fun _ _ => trivial) nvWRung 0
    (fun _ _ => trivial), ?_⟩
  intro h
  have hlen : (startMsg ([] : List UInt8)).length ≤ 256 := by decide
  simp only [wrapG, nvWA, OC.bind, ZK60.Lib.SegmentRun.JRunSoundClosure.Replay.jcNewOC, hlen, ↓reduceDIte] at h
  exact h

end ZK60.Lib.SegmentRun.JTowerSound.Wrap
