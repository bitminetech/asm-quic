import Proofs.QuicTlsHashARM64Equal

namespace Quic.TlsHash.ARM64
open Arm64

private theorem observed_entry (base delta : BitVec 64) (s : State)
    (e : EntryConditions base delta s) :
    ObservedReplay (program base) s (saveTrace base s.sp ++ callTrace base delta)
      (expectedCall base delta (savePrologue base s)) := by
  have saved := save_prologue base s e.aligned e.frameAligned e.grants
  have layout := prologue_tls_layout base s e.aligned e.frameAligned e.grants e.transcriptSeparate e.layout
  have callImage := prologue_call_image base delta s e.aligned e.frameAligned e.grants e.codeSeparate e.callImage
  have begin := save_prologue_observed base s e.aligned e.frameAligned e.grants
    e.running e.pc e.saveImage (fun i hi => e.codeSeparate i (by omega))
  have called := call_observed base delta (savePrologue base s) layout.running
    (by rw [saved.2.2.2.2, e.pc]) callImage
  exact begin.trans called

private theorem observed_return (base delta : BitVec 64) (s t : State)
    (e : EntryConditions base delta s)
    (post : ShaReturn (expectedCall base delta (savePrologue base s)) t) :
    ObservedReplay (program base) t (restoreTrace base (s.sp - 96) (s.readReg64 .lr))
      (restoreFull base t) := by
  let mid := savePrologue base s
  have saved := save_prologue base s e.aligned e.frameAligned e.grants
  have frame := prologue_restore_ready base s e.aligned e.frameAligned e.grants e.readable e.codeSeparate e.restoreImage
  have sep := prologue_frame_separated base s e.aligned e.frameAligned e.grants e.separate
  have ⟨al, access, loaded⟩ := restore_ready_after_crypto base delta mid t frame sep post
  have retpc : t.pc = base + 40 := post.1.trans
    (relocated_target base delta mid (by rw [saved.2.2.2.2, e.pc])).2.1
  have returned := restore_observed base t al access post.2.2.1 retpc loaded
  have sp := post.2.1
  change t.sp = (relocatedCall base delta mid).sp at sp
  rw [relocated_shape] at sp
  have tsp : t.sp = s.sp - 96 := by
    have kept : t.sp = mid.sp := by simpa [staged, State.advancePC, State.setPC, State.writeReg64] using sp
    exact kept.trans saved.1
  have out := full_restore base t al access
  have lr := callee_saved_lr base delta mid t sep post
  have finalPC : (restoreFull base t).pc = s.readReg64 .lr :=
    out.2.2.2.2.trans (lr.trans saved.2.1)
  rwa [tsp, finalPC] at returned

theorem caller_trace : CallerTraceExpected := by
  intro base delta a b ea eb same midA midB inA inB outA outB returnedA returnedB
  refine ⟨saveTrace base a.sp ++ callTrace base delta, restoreTrace base (a.sp - 96) (a.readReg64 .lr),
    rfl, rfl, observed_entry base delta a ea, ?_, observed_return base delta a outA ea returnedA, ?_⟩
  · rw [same.2.1]
    exact observed_entry base delta b eb
  · rw [same.2.1, same.2.2.2]
    exact observed_return base delta b outB eb returnedB

#print axioms caller_trace

end Quic.TlsHash.ARM64
