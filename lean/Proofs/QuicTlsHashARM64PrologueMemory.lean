import Proofs.QuicTlsHashARM64TailMemory
namespace Quic.TlsHash.ARM64
open Arm64

theorem save_prologue_memory (base : BitVec 64) (s : State) (aligned : s.spAligned = true)
    (frameAligned : (s.writeReg64 .sp (s.sp - 96)).spAligned = true)
    (grants : ∀ n : Nat, n < 12 → s.mem.canWrite (s.sp - 96 + BitVec.ofNat 64 (8*n)) 8 = true) :
    (savePrologue base s).mem = savedMemory s (s.sp - 96) 6 := by
  have left : s.mem.canWrite (s.sp - 96) 8 = true := by simpa using grants 0 (by decide)
  have right : s.mem.canWrite (s.sp - 96 + 8) 8 = true := by simpa using grants 1 (by decide)
  let first := (program base).evalInst (.stp .W64 (.gpr 29) .lr (.PreIndex .sp (-96))) s
  have shape : first = ((savePair s (s.sp - 96) (.gpr 29) .lr).writeReg64 .sp (s.sp - 96)).advancePC :=
    save_first base s aligned left right
  have sp : first.sp = s.sp - 96 := by rw [shape]; rfl
  have access : ∀ n : Nat, n < 12 → first.mem.canWrite (first.sp + BitVec.ofNat 64 (8*n)) 8 = true := by
    intro n hn
    rw [save_first_grants base s aligned left right, sp]
    exact grants n hn
  have align : first.spAligned = true := by simpa [State.spAligned, State.writeReg64, sp] using frameAligned
  change (saveTail base first).mem = _
  rw [save_tail_memory base first align access, sp, shape]
  simp [tailMemory, savedMemory, saveOrder, slot, savePair, State.advancePC, State.writeReg64,
    State.readReg64, State.setMem, RegFile.read]
end Quic.TlsHash.ARM64
