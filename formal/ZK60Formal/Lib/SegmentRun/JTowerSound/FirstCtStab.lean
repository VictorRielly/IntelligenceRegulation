/-
D102 step 7, lane J7 tower soundness, the first rung's split (option (a)), part (2), fourth piece: **the stability
`hstab` of the first-rung window on the tower root `c_T`** (ruling (a'): the restricted form the later lane uses,
members pairwise `LaterCut.LMemEq2` from the window's ENTRY start on).

The window's members (`FirstCtSub.csT`: the head rounds `headCt` at `aT`, the BAT round `batCt` at `a₃`) read the log
in two places only:
* the statement and the rung's data, through the cut readers `stM`, `cutL` at the parent message `m` the header holds
  at position `0` (`FirstCtRd.ctMsg`): frozen by `LaterCut.cutRd_hdr` once the chain's first entry is logged
  (`1 ≤ sEnt`);
* the W2 message `J.gYP P` at round `kr + 1`'s message of the reading (`hgy`, the W2 premise as in
  `First3.rd_head` / `rd_bat` / `st0_bat`): on the forest it is DISCHARGED for the log reader
  `gYlog (absLbl lbl₂) rootOf xW2 (proverLog A P)` when round `kr + 1`'s label is `keyBytes k ++ lbl₂` and its message
  names the root (`gyF_fam`: the round message is a logged keyed absorb, `LaterFamRd.lf_fam_msg`,
  `LaterCut.lc_absorb_logged`; a keyed absorb under `keyBytes k ++ lbl₂` reads under `lbl₂`, `absLbl_of_absK`).

**What is proved.** `absLbl_of_absK`, **`gyF_fam`** (the W2 reader frozen on the forest's step family); `childT_st_eq`
(the child's state agrees under two logs given the statement's cut readers and the W2 message agree); **`ctFam`**
(`hfam` of `LaterKWin2.lK2_stabF` at the `c_T` window's schedule `csT`, from members pairwise `LMemEq2` via
`LaterCut.lf_fam2`), `ctFam_log` (with `hgy` discharged by `gyF_fam`), **`ctW_stab`** (RunFS's `hstab` at a `c_T`
first-rung window `IsLWinK2` with schedule `csT`), `ctW_stab_log`.
Named premises (none carrying a conclusion): `hs1 : 1 ≤ sEnt` (the entry start is past the parent absorb at position
`0`); for the `_log` forms the instance identification `hgYP` (J's W2 reader is the log reader), `hlab`, `hmsg`,
`hrootOf` (as `FirstNest.first_fs_nest`'s). No probability bound.

Witness (`nonVacuity`): the parent message is read at a one-entry header prefix (`cs_take1`); failure fixture
`cs_take0`: at the empty prefix it is not (the entry start `1 ≤ sEnt` is what puts position `0` inside the logged
chain).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstCtSub

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.FirstCtStab

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.B6b.TowerExec (keyBytes absLbl)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JTower (JFirst JFam JFamEq jfam_take tailSt keyBytes_append_inj)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWin
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin2 (IsLWinK2 lK2_stabF)
open ZK60.Lib.SegmentRun.JTowerSound.LaterFamRd (lf_fam_msg)
open ZK60.Lib.SegmentRun.JTowerSound.LaterCut (absK cutRd cutRd_hdr lc_absorb_logged lf_fam2 lMemEq2_of_St LMemEq2)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtRd
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtSub

/-! ## 1. The W2 reader on the forest's step family -/

section Gy

/-- **A keyed absorb under `keyBytes k ++ lbl` reads under `lbl`.** -/
theorem absLbl_of_absK (k : Option Dig) (lbl : List UInt8) {L : ℕ} (y : QB L) (r : Dig)
    (h : absK (keyBytes k ++ lbl) y = some r) : absLbl lbl y = some r := by
  unfold absK at h
  unfold absLbl
  split at h
  · rename_i l x _ hd
    rw [hd]
    by_cases hl : keyBytes y.1 ++ l = keyBytes k ++ lbl
    · simp only [hl, ↓reduceIte] at h
      have hl' : l = lbl := (keyBytes_append_inj _ _ _ _ hl).2
      simpa [hl'] using h
    · simp [hl] at h
  all_goals cases h

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ} (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)

/-- **The W2 message read from the log is frozen on the forest's step family** (the forest twin of
`FirstNest.hgy_nest`): at round `i` of a reader from window `a`, whose label is `keyBytes k ++ lbl` and whose message
names the root. -/
theorem gyF_fam (Rr : Rounds) (WR : UInt64 → ℕ) (a i : ℕ) (k : Option Dig) (lbl : List UInt8)
    (hlab : Rr.lab i = keyBytes k ++ lbl) (hm : Rr.hasMsg i = true) {M E ν γ : Type} [Field E]
    (A : OC (QB L) Dig γ) (dec : List UInt8 → M) (rootOf : M → Option Dig)
    (hrootOf : ∀ x r, rootOf (dec x) = some r → x = r.toList) (xW2 : List (QB L × Dig) → Dig → ν → E) (c : ι)
    (s : ℕ) :
    JFamEq ((forestJ R Ks L st hinj hst).toEnc c) (toTFK R Ks L off) (stepsF R Ks L off Wf hW hW64) s
      (fun P Lr => (cRd Rr WR (Lr.drop a)).map
        (fun st => (st.1[i]?).map (fun r => ZK60.B6b.gYlog (absLbl lbl) rootOf xW2 (proverLog A P) (dec r.1)))) := by
  intro H P P' τ qs hc _ hq hpre _ Lr hLr
  beta_reduce
  rcases hcr : cRd Rr WR (Lr.drop a) with _ | ⟨ptr, pm, ds⟩
  · rfl
  · simp only [Option.map_some, Option.some.injEq]
    rcases hpi : ptr[i]? with _ | ⟨x, ds'⟩
    · rfl
    · simp only [Option.map_some, Option.some.injEq]
      refine (ZK60.B6b.gYlog_stable A (absLbl lbl) rootOf xW2 P P' hpre (dec x) (fun r hr => ?_)).symm
      have hx := hrootOf x r hr
      obtain ⟨d, hd⟩ := lf_fam_msg R Ks L off Wf hW hW64 τ Lr hLr Rr WR a hcr i x ds' hpi hm
      have hxr : digOf? x = some r := by
        rw [hx]
        exact digOf?_toList r
      obtain ⟨y, hy, hy'⟩ := lc_absorb_logged R Ks L off st hinj hst H c (Rr.lab i) x r hxr hc d hd
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp (hq y hy)
      rw [hlab] at hy'
      exact ⟨e, he, absLbl_of_absK k lbl e.1 r hy'⟩

end Gy

/-! ## 2. The child's state under two logs -/

section Child

variable {F μ ν Qc M₁ M₂ Sx : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype μ] [Fintype Qc] {L : ℕ}
variable (J : JFirst F μ ν Qc M₁ M₂ Sx (QB L))
variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
variable {γ : Type} (A : OC (QB L) Dig γ) (iP iA f : ℕ) (lbl : List UInt8) (aT : ℕ)

/-- **The child's state agrees under two logs** when the statement's cut readers agree at the parent message the
header holds and the W2 message the reading's round `kr + 1` names agrees. -/
theorem childT_st_eq (P P' : List (QB L × Dig)) (hdr : List (TItem × Dig)) (ρ : List (List UInt8 × List Dig))
    (hc : ∀ m, ctMsg lbl hdr = some m → cutL A lbl P m = cutL A lbl P' m
      ∧ stM J R Ks off st hinj hst A iP iA f lbl P m = stM J R Ks off st hinj hst A iP iA f lbl P' m)
    (hy : (ρ[J.kr + 1]?).map (fun r => J.gYP P (J.dec₂ r.1))
      = (ρ[J.kr + 1]?).map (fun r => J.gYP P' (J.dec₂ r.1))) :
    (childT J R Ks off st hinj hst A iP iA f lbl aT P).St hdr ρ
      = (childT J R Ks off st hinj hst A iP iA f lbl aT P').St hdr ρ := by
  have hGD : J.childG ((ctMsg lbl hdr).elim [] (cutL A lbl P))
        ((ctMsg lbl hdr).bind (stM J R Ks off st hinj hst A iP iA f lbl P))
      = J.childG ((ctMsg lbl hdr).elim [] (cutL A lbl P'))
        ((ctMsg lbl hdr).bind (stM J R Ks off st hinj hst A iP iA f lbl P'))
      ∧ J.childDat ((ctMsg lbl hdr).elim [] (cutL A lbl P))
        ((ctMsg lbl hdr).bind (stM J R Ks off st hinj hst A iP iA f lbl P))
      = J.childDat ((ctMsg lbl hdr).elim [] (cutL A lbl P'))
        ((ctMsg lbl hdr).bind (stM J R Ks off st hinj hst A iP iA f lbl P')) := by
    rcases hm : ctMsg lbl hdr with _ | m
    · exact ⟨rfl, rfl⟩
    · obtain ⟨h1, h2⟩ := hc m hm
      simp only [Option.elim_some, Option.bind_some]
      rw [h1, h2]
      exact ⟨rfl, rfl⟩
  show ZK60.B6b.rungSt (ZK60.B6b.rungRdCode J.p J.eF J.h J.kr J.t J.m2 J.hnQ J.gM J.gR (J.gYP P))
      (fun mo => J.childG (mo.elim [] (cutL A lbl P)) (mo.bind (stM J R Ks off st hinj hst A iP iA f lbl P)))
      (fun mo => J.childDat (mo.elim [] (cutL A lbl P)) (mo.bind (stM J R Ks off st hinj hst A iP iA f lbl P)))
      (ctMsg lbl hdr) (ρ.map (fun p => (J.dec₂ p.1, p.2.map halves)))
    = ZK60.B6b.rungSt (ZK60.B6b.rungRdCode J.p J.eF J.h J.kr J.t J.m2 J.hnQ J.gM J.gR (J.gYP P'))
      (fun mo => J.childG (mo.elim [] (cutL A lbl P')) (mo.bind (stM J R Ks off st hinj hst A iP iA f lbl P')))
      (fun mo => J.childDat (mo.elim [] (cutL A lbl P')) (mo.bind (stM J R Ks off st hinj hst A iP iA f lbl P')))
      (ctMsg lbl hdr) (ρ.map (fun p => (J.dec₂ p.1, p.2.map halves)))
  rw [J.rungSt_dat_congr
    (fun mo => J.childG (mo.elim [] (cutL A lbl P)) (mo.bind (stM J R Ks off st hinj hst A iP iA f lbl P)))
    (fun mo => J.childG (mo.elim [] (cutL A lbl P')) (mo.bind (stM J R Ks off st hinj hst A iP iA f lbl P')))
    (fun mo => J.childDat (mo.elim [] (cutL A lbl P)) (mo.bind (stM J R Ks off st hinj hst A iP iA f lbl P)))
    (fun mo => J.childDat (mo.elim [] (cutL A lbl P')) (mo.bind (stM J R Ks off st hinj hst A iP iA f lbl P')))
    (ctMsg lbl hdr) hGD.1 hGD.2]
  refine propext (ZK60.B6b.rungSt_withY_congr
    (ZK60.B6b.rungRdCode (ν := ν) J.p J.eF J.h J.kr J.t J.m2 J.hnQ J.gM J.gR (fun _ _ => 0)) (J.gYP P) (J.gYP P')
    _ _ _ _ ?_)
  show (((ρ.map (fun p => (J.dec₂ p.1, p.2.map halves)))[J.kr + 1]?).map (fun e => J.gYP P e.1)).getD 0
    = (((ρ.map (fun p => (J.dec₂ p.1, p.2.map halves)))[J.kr + 1]?).map (fun e => J.gYP P' e.1)).getD 0
  simp only [List.getElem?_map, Option.map_map, Function.comp_def]
  rw [hy]

/-! ## 3. `hfam` and `hstab` at the `c_T` window -/

variable (a₃ : ℕ) (labB : List UInt8)
variable (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)

/-- **The statement's cut readers agree** at a parent message a header prefix of a family reading holds, once the
chain's first entry is logged (`LaterCut.cutRd_hdr` at position `0`). -/
theorem ct_cut (c : ι) (H : QB L → Dig) (P P' : List (QB L × Dig)) {τ : List (ItF R Ks L × Dig)} {qs : List (QB L)}
    (hc : ((forestJ R Ks L st hinj hst).toEnc c).Chain H τ qs) (hτ : 0 < τ.length)
    (hq : ∀ y ∈ qs, y ∈ P.map Prod.fst) (hpre : P <+: P') (Lr : List (TItem × Dig))
    (hLr : JFam (toTFK R Ks L off) (stepsF R Ks L off Wf hW hW64) τ Lr) (hdr : List (TItem × Dig)) (hpr : hdr <+: Lr)
    (m : List UInt8) (hm : ctMsg lbl hdr = some m) :
    cutL A lbl P m = cutL A lbl P' m
      ∧ stM J R Ks off st hinj hst A iP iA f lbl P m = stM J R Ks off st hinj hst A iP iA f lbl P' m := by
  obtain ⟨d, hd⟩ := ctMsg_some hm
  have hlen : 0 < hdr.length := by
    rcases hdr with _ | ⟨e, hdr⟩
    · simp at hd
    · simp
  have hd' : Lr[0]? = some (TItem.absorb lbl m, d) := by
    obtain ⟨t, ht⟩ := hpr
    rw [← ht, List.getElem?_append_left hlen]
    exact hd
  exact ⟨(cutRd_hdr A R Ks off st hinj hst Wf hW hW64 lbl (fun Pc _ => Pc) [] H c hc P P' hq hpre Lr hLr 0 hτ m d
      hd').symm,
    (cutRd_hdr A R Ks off st hinj hst Wf hW hW64 lbl
      (fun Pc r => (parRd (forestJ R Ks L st hinj hst) (toTFK R Ks L off) iP iA f Pc r).bind J.childX) none H c hc
      P P' hq hpre Lr hLr 0 hτ m d hd').symm⟩

/-! The members' fields, as small `rfl` lemmas: the kernel then never compares the members at two different logs
(their states differ, and a failing comparison unfolds the rung's whole state). -/

theorem childT_a (P : List (QB L × Dig)) : (childT J R Ks off st hinj hst A iP iA f lbl aT P).a = aT := rfl

theorem childT_hR (P : List (QB L × Dig)) :
    (ZK60.Lib.SegmentRun.JTower.headSub (childT J R Ks off st hinj hst A iP iA f lbl aT P) (J.kr + 2)).R = J.R₂h :=
  rfl

theorem headCt_a (P : List (QB L × Dig)) : (headCt J R Ks off st hinj hst A iP iA f lbl aT P).a = aT := rfl

theorem headCt_R (P : List (QB L × Dig)) : (headCt J R Ks off st hinj hst A iP iA f lbl aT P).R = J.R₂h := rfl

theorem headCt_St (P : List (QB L × Dig)) :
    (headCt J R Ks off st hinj hst A iP iA f lbl aT P).St = (childT J R Ks off st hinj hst A iP iA f lbl aT P).St :=
  rfl

theorem batCt_a (P : List (QB L × Dig)) : (batCt J R Ks off st hinj hst A iP iA f lbl aT a₃ labB P).a = a₃ := rfl

theorem batCt_R (P : List (QB L × Dig)) :
    (batCt J R Ks off st hinj hst A iP iA f lbl aT a₃ labB P).R = J.R₃ labB := rfl

theorem batCt_St (P : List (QB L × Dig)) :
    (batCt J R Ks off st hinj hst A iP iA f lbl aT a₃ labB P).St
      = tailSt J.W (childT J R Ks off st hinj hst A iP iA f lbl aT P) (J.kr + 2) := rfl

/-- **The head member reads the same under two logs** from its window on. -/
theorem ct_head_mem (P P' : List (QB L × Dig)) (Lr : List (TItem × Dig))
    (hcut : ∀ m, ctMsg lbl (Lr.take aT) = some m → cutL A lbl P m = cutL A lbl P' m
      ∧ stM J R Ks off st hinj hst A iP iA f lbl P m = stM J R Ks off st hinj hst A iP iA f lbl P' m)
    (hy : (cRd J.R₂h Wf (Lr.drop aT)).map (fun st => (st.1[J.kr + 1]?).map (fun r => J.gYP P (J.dec₂ r.1)))
      = (cRd J.R₂h Wf (Lr.drop aT)).map (fun st => (st.1[J.kr + 1]?).map (fun r => J.gYP P' (J.dec₂ r.1)))) :
    LMemEq2 Wf Lr (headCt J R Ks off st hinj hst A iP iA f lbl aT P)
      (headCt J R Ks off st hinj hst A iP iA f lbl aT P') := by
  refine lMemEq2_of_St Wf Lr _ _
    ((headCt_a J R Ks off st hinj hst A iP iA f lbl aT P).trans (headCt_a J R Ks off st hinj hst A iP iA f lbl aT P').symm)
    ((headCt_R J R Ks off st hinj hst A iP iA f lbl aT P).trans (headCt_R J R Ks off st hinj hst A iP iA f lbl aT P').symm)
    (fun _ ptr hptr => Iff.of_eq ?_)
  rw [headCt_St, headCt_St, headCt_a]
  rw [headCt_R, headCt_a] at hptr
  refine childT_st_eq J R Ks off st hinj hst A iP iA f lbl aT P P' (Lr.take aT) ptr hcut ?_
  rcases hptr with rfl | ⟨pm, ds, hcr⟩
  · simp only [List.getElem?_nil, Option.map_none]
  · rw [hcr] at hy
    simp only [Option.map_some, Option.some.injEq] at hy
    exact hy

/-- **The BAT member's state, one direction** (as `First3.bat_st_eq`). -/
theorem ct_bat_side (X Y : List (QB L × Dig)) (Lr : List (TItem × Dig)) (ρ : List (List UInt8 × List Dig))
    (hcut : ∀ m, ctMsg lbl ((Lr.take a₃).take aT) = some m → cutL A lbl X m = cutL A lbl Y m
      ∧ stM J R Ks off st hinj hst A iP iA f lbl X m = stM J R Ks off st hinj hst A iP iA f lbl Y m)
    (hy : (cRd J.R₂h J.W ((Lr.take a₃).drop aT)).map
        (fun st => (st.1[J.kr + 1]?).map (fun r => J.gYP X (J.dec₂ r.1)))
      = (cRd J.R₂h J.W ((Lr.take a₃).drop aT)).map
        (fun st => (st.1[J.kr + 1]?).map (fun r => J.gYP Y (J.dec₂ r.1))))
    (hX : tailSt J.W (childT J R Ks off st hinj hst A iP iA f lbl aT X) (J.kr + 2) (Lr.take a₃) ρ) :
    tailSt J.W (childT J R Ks off st hinj hst A iP iA f lbl aT Y) (J.kr + 2) (Lr.take a₃) ρ := by
  unfold tailSt at hX ⊢
  rw [childT_a, childT_hR] at hX ⊢
  obtain ⟨ht, ptr, pm, ds, hcr, hl, hsX⟩ := hX
  refine ⟨ht, ptr, pm, ds, hcr, hl, ?_⟩
  rw [hcr] at hy
  simp only [Option.map_some, Option.some.injEq] at hy
  have hix : (ptr ++ ρ)[J.kr + 1]? = ptr[J.kr + 1]? := List.getElem?_append_left (by omega)
  rw [← childT_st_eq J R Ks off st hinj hst A iP iA f lbl aT X Y ((Lr.take a₃).take aT) (ptr ++ ρ) hcut
    (by rw [hix]; exact hy)]
  exact hsX

/-- **The BAT member reads the same under two logs** from its window on. -/
theorem ct_bat_mem (P P' : List (QB L × Dig)) (Lr : List (TItem × Dig))
    (hcut : ∀ m, ctMsg lbl ((Lr.take a₃).take aT) = some m → cutL A lbl P m = cutL A lbl P' m
      ∧ stM J R Ks off st hinj hst A iP iA f lbl P m = stM J R Ks off st hinj hst A iP iA f lbl P' m)
    (hy : (cRd J.R₂h J.W ((Lr.take a₃).drop aT)).map
        (fun st => (st.1[J.kr + 1]?).map (fun r => J.gYP P (J.dec₂ r.1)))
      = (cRd J.R₂h J.W ((Lr.take a₃).drop aT)).map
        (fun st => (st.1[J.kr + 1]?).map (fun r => J.gYP P' (J.dec₂ r.1)))) :
    LMemEq2 Wf Lr (batCt J R Ks off st hinj hst A iP iA f lbl aT a₃ labB P)
      (batCt J R Ks off st hinj hst A iP iA f lbl aT a₃ labB P') := by
  refine lMemEq2_of_St Wf Lr _ _
    ((batCt_a J R Ks off st hinj hst A iP iA f lbl aT a₃ labB P).trans
      (batCt_a J R Ks off st hinj hst A iP iA f lbl aT a₃ labB P').symm)
    ((batCt_R J R Ks off st hinj hst A iP iA f lbl aT a₃ labB P).trans
      (batCt_R J R Ks off st hinj hst A iP iA f lbl aT a₃ labB P').symm)
    (fun _ ρ _ => ?_)
  rw [batCt_St, batCt_St, batCt_a]
  exact ⟨fun h => ct_bat_side J R Ks off st hinj hst A iP iA f lbl aT a₃ P P' Lr ρ hcut hy h,
    fun h => ct_bat_side J R Ks off st hinj hst A iP iA f lbl aT a₃ P' P Lr ρ
      (fun m hm => ⟨(hcut m hm).1.symm, (hcut m hm).2.symm⟩) hy.symm h⟩

/-- **`hfam` at the `c_T` first-rung window**: the combined state of the schedule `csT` is frozen on a forest root's
step family from the entry start `sEnt ≥ 1` on, given the W2 reader frozen there (`hgy`, at every squeeze width). -/
theorem ctFam (c : ι) (sEnt : ℕ) (hs1 : 1 ≤ sEnt)
    (hgy : ∀ WR : UInt64 → ℕ, JFamEq ((forestJ R Ks L st hinj hst).toEnc c) (toTFK R Ks L off)
      (stepsF R Ks L off Wf hW hW64) sEnt (fun P Lr => (cRd J.R₂h WR (Lr.drop aT)).map
        (fun st => (st.1[J.kr + 1]?).map (fun r => J.gYP P (J.dec₂ r.1))))) :
    JFamEq ((forestJ R Ks L st hinj hst).toEnc c) (toTFK R Ks L off) (stepsF R Ks L off Wf hW hW64) sEnt
      (fun P X => allSt Wf (handL Wf (csT J R Ks off st hinj hst A iP iA f lbl aT a₃ labB P)) X) := by
  refine lf_fam2 Wf _ _ _ sEnt _ (fun H P P' τ qs hc hs hq hpre hans Lr hLr => ?_)
  have hτ : 0 < τ.length := by omega
  have hHead := ct_head_mem J R Ks off st hinj hst A iP iA f lbl aT Wf P P' Lr
    (ct_cut J R Ks off st hinj hst A iP iA f lbl Wf hW hW64 c H P P' hc hτ hq hpre Lr hLr _ (List.take_prefix _ _))
    (hgy Wf H P P' τ qs hc hs hq hpre hans Lr hLr)
  have hBat := ct_bat_mem J R Ks off st hinj hst A iP iA f lbl aT a₃ labB Wf P P' Lr
    (ct_cut J R Ks off st hinj hst A iP iA f lbl Wf hW hW64 c H P P' hc hτ hq hpre Lr hLr _
      ((List.take_prefix _ _).trans (List.take_prefix _ _)))
    (hgy J.W H P P' τ qs hc hs hq hpre hans (Lr.take a₃)
      (jfam_take (toTFK R Ks L off) (stepsF R Ks L off Wf hW hW64) τ Lr a₃ hLr))
  exact List.Forall₂.cons hHead (List.Forall₂.cons hBat List.Forall₂.nil)

/-- **`hfam` at the `c_T` window with the W2 reader the log reader** (`hgy` discharged by `gyF_fam`). -/
theorem ctFam_log (c : ι) (sEnt : ℕ) (hs1 : 1 ≤ sEnt) (k : Option Dig) (lbl₂ : List UInt8) {γ₂ : Type}
    (A₂ : OC (QB L) Dig γ₂) (rootOf : M₂ → Option Dig) (xW2 : List (QB L × Dig) → Dig → ν → F)
    (hgYP : J.gYP = fun P => ZK60.B6b.gYlog (absLbl lbl₂) rootOf xW2 (proverLog A₂ P))
    (hlab : J.lab₂ (J.kr + 1) = keyBytes k ++ lbl₂) (hmsg : J.hasMsg₂ (J.kr + 1) = true)
    (hrootOf : ∀ x r, rootOf (J.dec₂ x) = some r → x = r.toList) :
    JFamEq ((forestJ R Ks L st hinj hst).toEnc c) (toTFK R Ks L off) (stepsF R Ks L off Wf hW hW64) sEnt
      (fun P X => allSt Wf (handL Wf (csT J R Ks off st hinj hst A iP iA f lbl aT a₃ labB P)) X) := by
  refine ctFam J R Ks off st hinj hst A iP iA f lbl aT a₃ labB Wf hW hW64 c sEnt hs1 (fun WR => ?_)
  rw [hgYP]
  exact gyF_fam R Ks off st hinj hst Wf hW hW64 J.R₂h WR aT (J.kr + 1) k lbl₂ hlab hmsg A₂ J.dec₂ rootOf hrootOf xW2
    c sEnt

variable {W α : Type} {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {hdw : α → List (ItF R Ks L)} {w : W}
  {εmax : ENNReal} {sHd sEnt : ℕ} {kT : Option Dig} {domT : List UInt8} {hLT : (startMsg domT).length ≤ L}

/-- **RunFS's `hstab` at a `c_T` first-rung window** (`LaterKWin2.lK2_stabF` with `ctFam`). -/
theorem ctW_stab (hs1 : 1 ≤ sEnt)
    (hgy : ∀ WR : UInt64 → ℕ, JFamEq ((forestJ R Ks L st hinj hst).toEnc (Wd.root w)) (toTFK R Ks L off)
      (stepsF R Ks L off Wf hW hW64) sEnt (fun P Lr => (cRd J.R₂h WR (Lr.drop aT)).map
        (fun st => (st.1[J.kr + 1]?).map (fun r => J.gYP P (J.dec₂ r.1)))))
    (hw : IsLWinK2 R Ks st kT domT hLT off Wf (csT J R Ks off st hinj hst A iP iA f lbl aT a₃ labB)
      (skT J aT a₃ labB) εmax sHd sEnt Wd hdw w) :
    ∀ (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItF R Ks L × Dig)) (qs : List (QB L)),
      ((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).Chain H τ qs → Wd.inW w (τ.map Prod.fst) →
        (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        (Wd.St w P τ ↔ Wd.St w P' τ) ∧ ∀ (it : ItF R Ks L) (ds : List Dig),
          (Wd.St w P (τ ++ (stepsF R Ks L off Wf hW hW64).ents it ds)
            ↔ Wd.St w P' (τ ++ (stepsF R Ks L off Wf hW hW64).ents it ds)) :=
  lK2_stabF hw (ctFam J R Ks off st hinj hst A iP iA f lbl aT a₃ labB Wf hW hW64 (Wd.root w) sEnt hs1 hgy)

/-- **RunFS's `hstab` at a `c_T` first-rung window, the W2 reader the log reader.** -/
theorem ctW_stab_log (hs1 : 1 ≤ sEnt) (k : Option Dig) (lbl₂ : List UInt8) {γ₂ : Type}
    (A₂ : OC (QB L) Dig γ₂) (rootOf : M₂ → Option Dig) (xW2 : List (QB L × Dig) → Dig → ν → F)
    (hgYP : J.gYP = fun P => ZK60.B6b.gYlog (absLbl lbl₂) rootOf xW2 (proverLog A₂ P))
    (hlab : J.lab₂ (J.kr + 1) = keyBytes k ++ lbl₂) (hmsg : J.hasMsg₂ (J.kr + 1) = true)
    (hrootOf : ∀ x r, rootOf (J.dec₂ x) = some r → x = r.toList)
    (hw : IsLWinK2 R Ks st kT domT hLT off Wf (csT J R Ks off st hinj hst A iP iA f lbl aT a₃ labB)
      (skT J aT a₃ labB) εmax sHd sEnt Wd hdw w) :
    ∀ (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItF R Ks L × Dig)) (qs : List (QB L)),
      ((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).Chain H τ qs → Wd.inW w (τ.map Prod.fst) →
        (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        (Wd.St w P τ ↔ Wd.St w P' τ) ∧ ∀ (it : ItF R Ks L) (ds : List Dig),
          (Wd.St w P (τ ++ (stepsF R Ks L off Wf hW hW64).ents it ds)
            ↔ Wd.St w P' (τ ++ (stepsF R Ks L off Wf hW hW64).ents it ds)) :=
  lK2_stabF hw (ctFam_log J R Ks off st hinj hst A iP iA f lbl aT a₃ labB Wf hW hW64 (Wd.root w) sEnt hs1 k lbl₂ A₂
    rootOf xW2 hgYP hlab hmsg hrootOf)

end Child

/-! ## Fixtures -/

section NonVac

/-- **The parent message is read at a one-entry header prefix.** -/
theorem cs_take1 (d : Dig) : ctMsg [1] ([(TItem.absorb [1] [7], d), (TItem.squeeze 0, d)].take 1) = some [7] := by
  simp [ctMsg]

/-- **Failure fixture**: at the empty prefix the parent message is not read (the entry start `1 ≤ sEnt` puts
position `0` inside the logged chain). -/
theorem cs_take0 (d : Dig) : ctMsg [1] ([(TItem.absorb [1] [7], d), (TItem.squeeze 0, d)].take 0) = none := by
  simp [ctMsg]

/-- The component's non-vacuity (gate convention): the parent message read at a one-entry header prefix
(`cs_take1`); failure fixture `cs_take0` (not at the empty prefix). No probability bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Dig
  premises d := ctMsg [1] ([(TItem.absorb [1] [7], d), (TItem.squeeze 0, d)].take 0) = none
  honestAccepts d := ctMsg [1] ([(TItem.absorb [1] [7], d), (TItem.squeeze 0, d)].take 1) = some [7]

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  obtain ⟨d⟩ := (inferInstance : Nonempty Dig)
  exact ⟨d, cs_take0 d, cs_take1 d⟩

end NonVac

end ZK60.Lib.SegmentRun.JTowerSound.FirstCtStab
