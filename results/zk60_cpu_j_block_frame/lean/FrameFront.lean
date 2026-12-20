import FrameHeaderBridge
import FrameLimit

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 750000

namespace JointFrame

open Aeneas Aeneas.Std Result wire_field_reader
open ZK60.Exec (Dig)
open ZK60.Exec.Block
open ZK60.J.Blk (jLimit rdJHeader)
open D102.TranscriptBridge (toExecBytes)
open private WireFieldReader.observeResult from WireFieldReaderBridge
open private JointFrame.toRustResult from FrameHeaderBridge

abbrev Roots := Dig × Dig × Dig

def readRoots : Rd Roots :=
  Rd.bnd rdDig fun a => Rd.bnd rdDig fun h => Rd.bnd rdDig fun m => Rd.ret (a, h, m)

def nativeRoots (roots : Array U8 32#usize × Array U8 32#usize × Array U8 32#usize) : Roots :=
  (frameDigest roots.1, frameDigest roots.2.1, frameDigest roots.2.2)

theorem native_frame_roots (bytes : Slice U8) (pos : Usize) (inside : pos.val ≤ bytes.length) :
    ∃ r next, Reader.frame_roots ⟨bytes, pos⟩ = ok (r, ⟨bytes, next⟩) ∧ next.val ≤ bytes.length ∧
      readView nativeRoots bytes r next.val = readRoots (remainingBytes bytes pos.val) := by
  obtain ⟨a, afterA, readA, fitA, viewA⟩ := native_digest_view bytes pos inside
  cases a with
  | Err err =>
    refine ⟨.Err err, afterA, ?_, fitA, ?_⟩
    · simp [Reader.frame_roots, readA, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    · rw [readRoots, Rd.bnd, ← viewA]
      rfl
  | Ok a =>
    obtain ⟨h, afterH, readH, fitH, viewH⟩ := native_digest_view bytes afterA fitA
    have first : rdDig (remainingBytes bytes pos.val) = .ok (frameDigest a, remainingBytes bytes afterA.val) := viewA.symm
    cases h with
    | Err err =>
      refine ⟨.Err err, afterH, ?_, fitH, ?_⟩
      · simp [Reader.frame_roots, readA, readH, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      · rw [readRoots, Rd.bnd_of_ok first, Rd.bnd, ← viewH]
        rfl
    | Ok h =>
      obtain ⟨m, afterM, readM, fitM, viewM⟩ := native_digest_view bytes afterH fitH
      have second : rdDig (remainingBytes bytes afterA.val) = .ok (frameDigest h, remainingBytes bytes afterH.val) := viewH.symm
      cases m with
      | Err err =>
        refine ⟨.Err err, afterM, ?_, fitM, ?_⟩
        · simp [Reader.frame_roots, readA, readH, readM, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        · rw [readRoots, Rd.bnd_of_ok first, Rd.bnd_of_ok second, Rd.bnd, ← viewM]
          rfl
      | Ok m =>
        refine ⟨.Ok (a, h, m), afterM, ?_, fitM, ?_⟩
        · simp [Reader.frame_roots, readA, readH, readM, core.result.Result.Insts.CoreOpsTry.branch]
        · have third : rdDig (remainingBytes bytes afterH.val) = .ok (frameDigest m, remainingBytes bytes afterM.val) := viewM.symm
          rw [readRoots, Rd.bnd_of_ok first, Rd.bnd_of_ok second, Rd.bnd_of_ok third]
          rfl

def readFrameFront (g : Geom) (index : Nat) (rev : Bool) (binding start : Dig) : Rd Roots := fun bytes =>
  match jLimit g 26 index rev 1048576 with
  | .error err => .error err
  | .ok limit =>
    if limit < bytes.length then .error "joint classifier block exceeds expected extent"
    else Rd.bnd (rdJHeader 28 index binding start) (fun _ => readRoots) bytes

private theorem convert_frame_extent :
    alloc.string.String.Insts.CoreConvertFromShared0Str.from (toStr "joint classifier block exceeds expected extent") =
      ok "joint classifier block exceeds expected extent" := by
  have text : String.fromUTF8? (wireStrBytes (toStr "joint classifier block exceeds expected extent")) =
      some "joint classifier block exceeds expected extent" := by decide +kernel
  simp only [alloc.string.String.Insts.CoreConvertFromShared0Str.from, text]

abbrev NativeFront := Array U8 32#usize × Array U8 32#usize × Array U8 32#usize × Usize

def frontView (bytes : Slice U8) (front : NativeFront) : Roots × List UInt8 :=
  ((frameDigest front.1, frameDigest front.2.1, frameDigest front.2.2.1), remainingBytes bytes front.2.2.2.val)

private theorem no_model_header (bytes : Slice U8) (index : Usize) (binding start : Array U8 32#usize)
    (err : String) (ran : joint_header bytes index binding start = ok (.Err err)) :
    ∃ reason, rdJHeader 28 index.val (frameDigest binding) (frameDigest start) (toExecBytes bytes.val) = .error reason := by
  cases model : rdJHeader 28 index.val (frameDigest binding) (frameDigest start) (toExecBytes bytes.val) with
  | error reason => exact ⟨reason, rfl⟩
  | ok result =>
    obtain ⟨⟨⟩, rest⟩ := result
    obtain ⟨_, exactBytes⟩ := (header_read_iff 28 index.val (frameDigest binding) (frameDigest start) _ _).mp model
    have actual : (toExecBytes bytes.val).drop 88 = rest := by
      rw [exactBytes]
      have length : (headerPrefix 28 index.val (frameDigest binding) (frameDigest start)).length = 88 :=
        headerPrefix_length ..
      rw [← length, List.drop_left]
    rw [← actual] at model
    have agreed := (joint_header_accepts bytes index binding start).mpr model
    rw [ran] at agreed
    cases Result.ok_injective agreed

theorem native_frame_start (bytes : Slice U8) (layout : FrameLayout) (g : Geom)
    (placed : FrameLayoutModels layout g) (index : Usize) (binding start : Array U8 32#usize) :
    ∃ result, frame_start bytes layout index binding start = ok result ∧
      (WireFieldReader.observeResult (frontView bytes) result).toOption =
        (readFrameFront g index.val layout.revision2 (frameDigest binding) (frameDigest start)
          (toExecBytes bytes.val)).toOption ∧
      ∀ native, result = .Ok native → native.2.2.2.val ≤ bytes.length := by
  have limEq := native_frame_limit layout g placed index
  unfold readFrameFront
  cases lm : (frame_limit layout index).match with
  | vis eff resume =>
    have lim := Result.match.isVis.mp lm
    simp [lim] at limEq
  | div =>
    have lim := Result.match.isDiv.mp lm
    simp [lim] at limEq
  | ok limit =>
    have lim := Result.match.isOk.mp lm
    have exactLimit : WireFieldReader.observeResult UScalar.val limit =
        jLimit g 26 index.val layout.revision2 1048576 := by
      simpa only [lim, bind_ok, Result.ok.injEq] using limEq
    rw [← exactLimit]
    cases limit with
    | Err err =>
      refine ⟨.Err err, ?_, rfl, ?_⟩
      · simp [frame_start, lim, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      · intro roots h
        cases h
    | Ok limit =>
      by_cases over : limit.val < bytes.length
      · refine ⟨.Err "joint classifier block exceeds expected extent", ?_, ?_, ?_⟩
        · simp [frame_start, lim, core.result.Result.Insts.CoreOpsTry.branch, over, convert_frame_extent]
        · simp [WireFieldReader.observeResult, toExecBytes, over]
        · intro roots h
          cases h
      · have short : ¬ limit.val < (toExecBytes bytes.val).length := by
          simpa only [toExecBytes, List.length_map] using over
        have exactHeader := native_joint_header bytes index binding start
        cases headerResult : exactJointHeader bytes index binding start with
        | error err =>
            have header : joint_header bytes index binding start = ok (.Err err) := by
              simpa [headerResult, JointFrame.toRustResult] using exactHeader
            obtain ⟨reason, refused⟩ := no_model_header bytes index binding start err header
            refine ⟨.Err err, ?_, ?_, ?_⟩
            · simp [frame_start, lim, header, core.result.Result.Insts.CoreOpsTry.branch, over,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
            · simp only [WireFieldReader.observeResult, short, ↓reduceIte, Rd.bnd, refused, Except.toOption]
            · intro roots h
              cases h
        | ok unit =>
            cases unit
            have header : joint_header bytes index binding start = ok (.Ok ()) := by
              simpa [headerResult, JointFrame.toRustResult] using exactHeader
            have readHeader := (joint_header_accepts bytes index binding start).mp header
            obtain ⟨_, relevant⟩ :=
              (header_read_iff 28 index.val (frameDigest binding) (frameDigest start) _ _).mp readHeader
            have room : (88#usize).val ≤ bytes.length := by
              have counted := congrArg List.length relevant
              simp only [toExecBytes, List.length_map, List.length_append, headerPrefix_length] at counted
              have measured : bytes.length = 88 + (List.drop 88 (toExecBytes bytes.val)).length := counted
              have nativeHeaderSize : (88#usize).val = 88 := by scalar_tac
              rw [nativeHeaderSize]
              omega
            obtain ⟨roots, after, read, fit, model⟩ := native_frame_roots bytes 88#usize room
            have restView : remainingBytes bytes (88#usize).val = (toExecBytes bytes.val).drop 88 := by
              simp only [remainingBytes, show (88#usize).val = 88 by scalar_tac]
            rw [restView] at model
            cases roots with
            | Err err =>
              refine ⟨.Err err, ?_, ?_, ?_⟩
              · simp [frame_start, lim, over, header, native_run_header, read, core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
              · simp only [WireFieldReader.observeResult, short, ↓reduceIte, Rd.bnd, readHeader]
                rw [← model]
                rfl
              · intro roots h
                cases h
            | Ok roots =>
              rcases roots with ⟨a, h, m⟩
              refine ⟨.Ok (a, h, m, after), ?_, ?_, ?_⟩
              · simp [frame_start, lim, over, header, native_run_header, read, core.result.Result.Insts.CoreOpsTry.branch]
              · simp only [WireFieldReader.observeResult, short, ↓reduceIte, Rd.bnd, readHeader]
                rw [← model]
                rfl
              · intro native same
                have equal := core.result.Result.Ok.inj same
                subst native
                exact fit

end JointFrame

#print axioms JointFrame.native_frame_roots
#print axioms JointFrame.native_frame_start
