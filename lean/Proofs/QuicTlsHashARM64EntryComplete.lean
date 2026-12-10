import Proofs.QuicTlsHashARM64Original
import Proofs.QuicTlsHashARM64EntryImages
import Proofs.QuicTlsHashARM64EntryLayout
namespace Quic.TlsHash.ARM64
open Arm64

theorem prologue_frame_separated (base : BitVec 64) (s : State) (aligned : s.spAligned = true)
    (frameAligned : ((s.writeReg64 .sp (s.sp - 96)).spAligned) = true)
    (grants : ∀ n : Nat, n < 12 → s.mem.canWrite (s.sp - 96 + BitVec.ofNat 64 (8*n)) 8 = true)
    (sep : FrameSeparated base (s.writeReg64 .sp (s.sp - 96))) :
    FrameSeparated base (savePrologue base s) := by
  have pre := save_prologue base s aligned frameAligned grants
  have sp := pre.1
  have x := pre.2.2.1
  constructor
  · intro n hn i hi
    have h := sep.stack n hn i hi
    simp only [OutOfWrites] at h ⊢
    rw [sp, x]
    simpa [State.writeReg64, State.readReg64] using h
  · intro off ho i hi
    have h := sep.code off ho i hi
    simp only [OutOfWrites] at h ⊢
    rw [sp, x]
    simpa [State.writeReg64, State.readReg64] using h

theorem entry_to_digest_from_entry (run : State → State → Prop) (base delta : BitVec 64)
    (s : State) (aligned : s.spAligned = true)
    (frameAligned : ((s.writeReg64 .sp (s.sp - 96)).spAligned) = true)
    (grants : ∀ n : Nat, n < 12 → s.mem.canWrite (s.sp - 96 + BitVec.ofNat 64 (8*n)) 8 = true)
    (readable : ∀ n : Nat, n < 12 → s.mem.canRead (s.sp - 96 + BitVec.ofNat 64 (8*n)) 8 = true)
    (running : s.status = .Running) (pc : s.pc = base) (saveImage : SaveImage base s.mem)
    (callImage : CallImage base delta s.mem) (restoreImage : RestoreImage base s.mem)
    (codeSeparate : ∀ i < 68, ∀ j < 96, base + BitVec.ofNat 64 i ≠ s.sp - 96 + BitVec.ofNat 64 j)
    (layout : TlsLayout (s.writeReg64 .sp (s.sp - 96)))
    (separate : FrameSeparated base (s.writeReg64 .sp (s.sp - 96)))
    (transcriptSeparate : ∀ i < 7464, ∀ j < 96,
      s.readReg64 .x0 + 704 + BitVec.ofNat 64 i ≠ s.sp - 96 + BitVec.ofNat 64 j)
    (contract : ShaContract run (base + 36 + delta)) :
    ∃ t, Steps (program base) s (savePrologue base s) ∧
      Steps (program base) (savePrologue base s) (relocatedCall base delta (savePrologue base s)) ∧
      run (relocatedCall base delta (savePrologue base s)) t ∧
      Steps (program base) t (restoreFull base t) ∧
      (restoreFull base t).pc = s.readReg64 .lr ∧ (restoreFull base t).sp = s.sp ∧
      (restoreFull base t).readReg64 .x0 = 0 ∧
      ∀ i, i < 32 → UInt8.ofNat ((restoreFull base t).mem.read8
        (s.readReg64 .x0 + 616 + BitVec.ofNat 64 i)).toNat =
        (digest s.mem (s.readReg64 .x0 + 704 + 24)
          (s.mem.read64 (s.readReg64 .x0 + 704 + 16)).toNat).toList[i]! := by
  apply entry_to_original_digest run base delta s aligned frameAligned grants running pc saveImage
    (fun i hi => codeSeparate i (by omega))
  · exact prologue_tls_layout base s aligned frameAligned grants transcriptSeparate layout
  · exact prologue_call_image base delta s aligned frameAligned grants codeSeparate callImage
  · exact prologue_restore_ready base s aligned frameAligned grants readable codeSeparate restoreImage
  · exact prologue_frame_separated base s aligned frameAligned grants separate
  · exact transcriptSeparate
  · exact contract
end Quic.TlsHash.ARM64
