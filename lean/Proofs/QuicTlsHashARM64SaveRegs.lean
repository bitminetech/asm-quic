import Proofs.QuicTlsHashARM64SavedSlots
namespace Quic.TlsHash.ARM64
open Arm64

theorem save_other_registers (base : BitVec 64) (s : State) (off : BitVec 64) (a b r : Reg)
    (aligned : s.spAligned = true) (left : s.mem.canWrite (s.sp + off) 8 = true)
    (right : s.mem.canWrite (s.sp + off + 8) 8 = true) :
    (saveOther base s off a b).readReg64 r = s.readReg64 r := by
  unfold saveOther
  rw [save_offset base s off a b aligned left right]
  simp [savePair, State.advancePC, State.setMem, State.readReg64]

theorem save_other_memory (base : BitVec 64) (s : State) (off : BitVec 64) (a b : Reg)
    (aligned : s.spAligned = true) (left : s.mem.canWrite (s.sp + off) 8 = true)
    (right : s.mem.canWrite (s.sp + off + 8) 8 = true) :
    (saveOther base s off a b).mem =
      (s.mem.write64 (s.sp + off) (s.readReg64 a)).write64 (s.sp + off + 8) (s.readReg64 b) := by
  unfold saveOther
  rw [save_offset base s off a b aligned left right]
  rfl
end Quic.TlsHash.ARM64
