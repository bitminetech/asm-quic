import Proofs.QuicTlsHashARM64SaveOutside
import Proofs.QuicTlsHashARM64Memory
import Proofs.QuicTlsHashARM64ReadPreserve
import Proofs.QuicTlsHashARM64WritePreserve
namespace Quic.TlsHash.ARM64
open Arm64

theorem prologue_header (base : BitVec 64) (s : State) (aligned : s.spAligned = true)
    (frameAligned : ((s.writeReg64 .sp (s.sp - 96)).spAligned) = true)
    (grants : ∀ n : Nat, n < 12 → s.mem.canWrite (s.sp - 96 + BitVec.ofNat 64 (8*n)) 8 = true)
    (separate : ∀ i < 7464, ∀ j < 96,
      s.readReg64 .x0 + 704 + BitVec.ofNat 64 i ≠ s.sp - 96 + BitVec.ofNat 64 j)
    (off : Nat) (bound : off + 8 ≤ 7464) :
    (savePrologue base s).mem.read64 (s.readReg64 .x0 + 704 + BitVec.ofNat 64 off) =
      s.mem.read64 (s.readReg64 .x0 + 704 + BitVec.ofNat 64 off) := by
  apply read64_agrees
  intro i hi
  apply save_prologue_outside base s _ aligned frameAligned grants
  intro j hj
  have h := separate (off+i) (by omega) j hj
  simpa [BitVec.ofNat_add, BitVec.add_assoc] using h

theorem prologue_tls_layout (base : BitVec 64) (s : State) (aligned : s.spAligned = true)
    (frameAligned : ((s.writeReg64 .sp (s.sp - 96)).spAligned) = true)
    (grants : ∀ n : Nat, n < 12 → s.mem.canWrite (s.sp - 96 + BitVec.ofNat 64 (8*n)) 8 = true)
    (separate : ∀ i < 7464, ∀ j < 96,
      s.readReg64 .x0 + 704 + BitVec.ofNat 64 i ≠ s.sp - 96 + BitVec.ofNat 64 j)
    (layout : TlsLayout (s.writeReg64 .sp (s.sp - 96))) : TlsLayout (savePrologue base s) := by
  have pre := save_prologue base s aligned frameAligned grants
  have sp := pre.1
  have x := pre.2.2.1
  have st := pre.2.2.2.1
  have h0 := prologue_header base s aligned frameAligned grants separate 0 (by decide)
  have h8 := prologue_header base s aligned frameAligned grants separate 8 (by decide)
  have h16 := prologue_header base s aligned frameAligned grants separate 16 (by decide)
  simp only [BitVec.add_zero] at h0
  change (savePrologue base s).mem.read64 (s.readReg64 .x0 + 704 + 8) = _ at h8
  change (savePrologue base s).mem.read64 (s.readReg64 .x0 + 704 + 16) = _ at h16
  have wr := save_prologue_preserves_write base s aligned frameAligned grants
  constructor
  · rw [x]
    simpa [State.writeReg64, State.readReg64] using layout.aligned
  · rw [x]
    simpa [State.writeReg64, State.readReg64] using layout.extent
  · rw [x, h0]
    simpa [State.writeReg64, State.readReg64] using layout.size
  · rw [x, h8]
    simpa [State.writeReg64, State.readReg64] using layout.offset
  · rw [x, h16]
    simpa [State.writeReg64, State.readReg64] using layout.count
  · rw [x]
    apply save_prologue_preserves_read base s aligned frameAligned grants
    simpa [State.writeReg64, State.readReg64] using layout.readHeader
  · rw [x, h16]
    apply save_prologue_preserves_read base s aligned frameAligned grants
    simpa [State.writeReg64, State.readReg64] using layout.readBytes
  · rw [x, wr]
    simpa [State.writeReg64, State.readReg64] using layout.writeDigest
  · simpa [st, State.writeReg64] using layout.running
  · simpa [sp, State.writeReg64] using layout.stackLower
  · simpa [sp, State.writeReg64] using layout.stackAligned
  · rw [sp]
    apply save_prologue_preserves_read base s aligned frameAligned grants
    simpa [State.writeReg64] using layout.stackRead
  · rw [sp, wr]
    simpa [State.writeReg64] using layout.stackWrite
  · rw [sp, x]
    simpa [State.writeReg64, State.readReg64] using layout.separate
end Quic.TlsHash.ARM64
