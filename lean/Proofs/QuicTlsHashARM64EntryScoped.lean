import Expected.QuicTlsHashARM64
import Proofs.QuicTlsHashARM64EntryFrame
import Proofs.QuicTlsHashARM64EntryLayout
import Proofs.QuicTlsHashARM64EntryComplete
namespace Quic.TlsHash.ARM64
open Arm64

theorem entry_scoped_without_registers (run : State → State → Prop) (base delta : BitVec 64) (s : State)
    (e : EntryConditions base delta s) (contract : ShaContract run (base + 36 + delta)) :
    ∃ t, Steps (program base) s (savePrologue base s) ∧
      Steps (program base) (savePrologue base s) (expectedCall base delta (savePrologue base s)) ∧
      run (expectedCall base delta (savePrologue base s)) t ∧
      Steps (program base) t (restoreFull base t) ∧
      (restoreFull base t).pc = s.readReg64 .lr ∧ (restoreFull base t).sp = s.sp ∧
      (restoreFull base t).status = .Running ∧ (restoreFull base t).readReg64 .x0 = 0 ∧
      (∀ a, (∀ j < 96, a ≠ s.sp - 96 + BitVec.ofNat 64 j) →
        OutOfWrites (s.writeReg64 .sp (s.sp - 96)) a → (restoreFull base t).mem.cells a = s.mem.cells a) ∧
      (∀ i, i < 32 → UInt8.ofNat ((restoreFull base t).mem.read8
        (s.readReg64 .x0 + 616 + BitVec.ofNat 64 i)).toNat =
        (digest s.mem (s.readReg64 .x0 + 704 + 24)
          (s.mem.read64 (s.readReg64 .x0 + 704 + 16)).toNat).toList[i]!) := by
  have layout := prologue_tls_layout base s e.aligned e.frameAligned e.grants e.transcriptSeparate e.layout
  have callImage := prologue_call_image base delta s e.aligned e.frameAligned e.grants e.codeSeparate e.callImage
  have frame := prologue_restore_ready base s e.aligned e.frameAligned e.grants e.readable e.codeSeparate e.restoreImage
  have sep := prologue_frame_separated base s e.aligned e.frameAligned e.grants e.separate
  have input := digest_before_prologue base s e.aligned e.frameAligned e.grants layout e.transcriptSeparate
  have pre := save_prologue base s e.aligned e.frameAligned e.grants
  obtain ⟨t, a, b, c, post, d, pc, sp, zero, hash⟩ := entry_to_return_with_post run base delta s
    e.aligned e.frameAligned e.grants e.running e.pc e.saveImage
    (fun i hi => e.codeSeparate i (by omega)) layout callImage frame sep contract
  refine ⟨t, a, b, c, d, pc, sp, caller_status_after_crypto base delta _ _ frame sep post, zero, ?_, ?_⟩
  · intro addr outside writes
    apply caller_frame_after_crypto base delta s t e.aligned e.frameAligned e.grants frame sep post addr outside
    simp only [OutOfWrites] at writes ⊢
    rw [pre.1, pre.2.2.1]
    simpa [State.writeReg64, State.readReg64] using writes
  · intro i hi
    have h := hash i hi
    rw [input, pre.2.2.1] at h
    exact h
end Quic.TlsHash.ARM64
