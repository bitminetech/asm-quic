import Proofs.QuicTlsHashARM64EntryScoped
import Proofs.QuicTlsHashARM64RestoreRegs
namespace Quic.TlsHash.ARM64
open Arm64

theorem caller_saved_register_after_crypto (base delta : BitVec 64) (s t : State)
    (e : EntryConditions base delta s) (frame : RestoreReady base (savePrologue base s))
    (separate : FrameSeparated base (savePrologue base s))
    (post : ShaReturn (relocatedCall base delta (savePrologue base s)) t) (r : Fin 11) :
    (restoreFull base t).readReg64 (.gpr (BitVec.ofNat 5 (19+r.val))) =
      s.readReg64 (.gpr (BitVec.ofNat 5 (19+r.val))) := by
  let mid := savePrologue base s
  have ⟨al, access, _⟩ := restore_ready_after_crypto base delta mid t frame separate post
  have cells := callee_cells base delta mid t post
  have tsp : t.sp = mid.sp := by
    have k := post.2.1
    rw [relocated_shape] at k
    simpa [staged, State.advancePC, State.setPC, State.writeReg64] using k
  have msp : mid.sp = s.sp - 96 := (save_prologue base s e.aligned e.frameAligned e.grants).1
  have stored : mid.mem = savedMemory s (s.sp - 96) 6 :=
    save_prologue_memory base s e.aligned e.frameAligned e.grants
  by_cases h : r.val < 10
  · rw [restore_saved_register base t al access r.val h]
    have unchanged : t.mem.read64 (slot t.sp (r.val+2)) = mid.mem.read64 (slot mid.sp (r.val+2)) := by
      rw [tsp]
      apply read64_agrees
      intro i hi
      apply cells
      exact separate.stack (r.val+2) (by omega) i hi
    rw [unchanged, msp, stored]
    have index : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨ r.val = 4 ∨
        r.val = 5 ∨ r.val = 6 ∨ r.val = 7 ∨ r.val = 8 ∨ r.val = 9 := by omega
    rcases index with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
    · rw [h0]
      exact (saved_pair s (s.sp - 96) 6 (by decide) (k := 1) (by decide)).1
    · rw [h1]
      exact (saved_pair s (s.sp - 96) 6 (by decide) (k := 1) (by decide)).2
    · rw [h2]
      exact (saved_pair s (s.sp - 96) 6 (by decide) (k := 2) (by decide)).1
    · rw [h3]
      exact (saved_pair s (s.sp - 96) 6 (by decide) (k := 2) (by decide)).2
    · rw [h4]
      exact (saved_pair s (s.sp - 96) 6 (by decide) (k := 3) (by decide)).1
    · rw [h5]
      exact (saved_pair s (s.sp - 96) 6 (by decide) (k := 3) (by decide)).2
    · rw [h6]
      exact (saved_pair s (s.sp - 96) 6 (by decide) (k := 4) (by decide)).1
    · rw [h7]
      exact (saved_pair s (s.sp - 96) 6 (by decide) (k := 4) (by decide)).2
    · rw [h8]
      exact (saved_pair s (s.sp - 96) 6 (by decide) (k := 5) (by decide)).1
    · rw [h9]
      exact (saved_pair s (s.sp - 96) 6 (by decide) (k := 5) (by decide)).2
  · have last : r.val = 10 := by omega
    rw [last]
    exact caller_frame_pointer_after_crypto base delta s t e.aligned e.frameAligned e.grants frame separate post

theorem outcome_from_post (run : State → State → Prop) (base delta : BitVec 64) (s : State)
    (e : EntryConditions base delta s)
    (resume : ∃ t, run (expectedCall base delta (savePrologue base s)) t ∧
      ShaReturn (expectedCall base delta (savePrologue base s)) t) :
    CallerOutcome base delta run s := by
  have layout := prologue_tls_layout base s e.aligned e.frameAligned e.grants e.transcriptSeparate e.layout
  have callImage := prologue_call_image base delta s e.aligned e.frameAligned e.grants e.codeSeparate e.callImage
  have frame := prologue_restore_ready base s e.aligned e.frameAligned e.grants e.readable e.codeSeparate e.restoreImage
  have sep := prologue_frame_separated base s e.aligned e.frameAligned e.grants e.separate
  have input := digest_before_prologue base s e.aligned e.frameAligned e.grants layout e.transcriptSeparate
  have pre := save_prologue base s e.aligned e.frameAligned e.grants
  obtain ⟨t, a, b, c, post, d, pc, sp, zero, hash⟩ := entry_to_return_from_post run base delta s
    e.aligned e.frameAligned e.grants e.running e.pc e.saveImage
    (fun i hi => e.codeSeparate i (by omega)) layout callImage frame sep resume
  refine ⟨t, a, b, c, d, pc, sp, caller_status_after_crypto base delta _ _ frame sep post, zero,
    caller_saved_register_after_crypto base delta s t e frame sep post, ?_, ?_⟩
  · intro addr outside writes
    apply caller_frame_after_crypto base delta s t e.aligned e.frameAligned e.grants frame sep post addr outside
    simp only [OutOfWrites] at writes ⊢
    rw [pre.1, pre.2.2.1]
    simpa [State.writeReg64, State.readReg64] using writes
  · intro i hi
    have h := hash i hi
    rw [input, pre.2.2.1] at h
    exact h

theorem equal : EqualExpected := by
  intro run base delta s e contract
  have layout := prologue_tls_layout base s e.aligned e.frameAligned e.grants e.transcriptSeparate e.layout
  have saved := save_prologue base s e.aligned e.frameAligned e.grants
  have midpc : (savePrologue base s).pc = base + 28 := by
    rw [saved.2.2.2.2, e.pc]
  exact outcome_from_post run base delta s e
    (contract _ (relocated_target base delta _ midpc).1
      (relocated_preconditions base delta _ (layout_satisfies _ layout)))

#print axioms equal
end Quic.TlsHash.ARM64
