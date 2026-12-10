import Proofs.QuicTlsHashARM64SaveOutside
import Proofs.QuicTlsHashARM64Memory

import Proofs.QuicTlsHashARM64ReadPreserve
namespace Quic.TlsHash.ARM64
open Arm64

theorem prologue_fetch (base : BitVec 64) (s : State) (aligned : s.spAligned = true)
    (frameAligned : ((s.writeReg64 .sp (s.sp - 96)).spAligned) = true)
    (grants : ∀ n : Nat, n < 12 → s.mem.canWrite (s.sp - 96 + BitVec.ofNat 64 (8*n)) 8 = true)
    (separate : ∀ i < 68, ∀ j < 96, base + BitVec.ofNat 64 i ≠ s.sp - 96 + BitVec.ofNat 64 j)
    (off : Nat) (bound : off + 4 ≤ 68) :
    (program base).fetchMem (savePrologue base s).mem (base + BitVec.ofNat 64 off) =
      (program base).fetchMem s.mem (base + BitVec.ofNat 64 off) := by
  apply fetch_agrees
  intro i hi
  apply save_prologue_outside base s _ aligned frameAligned grants
  intro j hj
  have h := separate (off+i) (by omega) j hj
  simpa [BitVec.ofNat_add, BitVec.add_assoc] using h

theorem prologue_call_image (base delta : BitVec 64) (s : State) (aligned : s.spAligned = true)
    (frameAligned : ((s.writeReg64 .sp (s.sp - 96)).spAligned) = true)
    (grants : ∀ n : Nat, n < 12 → s.mem.canWrite (s.sp - 96 + BitVec.ofNat 64 (8*n)) 8 = true)
    (separate : ∀ i < 68, ∀ j < 96, base + BitVec.ofNat 64 i ≠ s.sp - 96 + BitVec.ofNat 64 j)
    (image : CallImage base delta s.mem) : CallImage base delta (savePrologue base s).mem := by
  constructor
  · simpa using (prologue_fetch base s aligned frameAligned grants separate 28 (by decide)).trans image.first
  · simpa using (prologue_fetch base s aligned frameAligned grants separate 32 (by decide)).trans image.second
  · simpa using (prologue_fetch base s aligned frameAligned grants separate 36 (by decide)).trans image.branch

theorem prologue_restore_ready (base : BitVec 64) (s : State) (aligned : s.spAligned = true)
    (frameAligned : ((s.writeReg64 .sp (s.sp - 96)).spAligned) = true)
    (grants : ∀ n : Nat, n < 12 → s.mem.canWrite (s.sp - 96 + BitVec.ofNat 64 (8*n)) 8 = true)
    (readable : ∀ n : Nat, n < 12 → s.mem.canRead (s.sp - 96 + BitVec.ofNat 64 (8*n)) 8 = true)
    (separate : ∀ i < 68, ∀ j < 96, base + BitVec.ofNat 64 i ≠ s.sp - 96 + BitVec.ofNat 64 j)
    (image : RestoreImage base s.mem) : RestoreReady base (savePrologue base s) := by
  have sp := (save_prologue base s aligned frameAligned grants).1
  refine ⟨?_, ?_, ?_⟩
  · simpa [State.spAligned, State.writeReg64, sp] using frameAligned
  · intro n hn
    rw [sp]
    exact save_prologue_preserves_read base s aligned frameAligned grants _ _ (readable n hn)
  · constructor
    · simpa using (prologue_fetch base s aligned frameAligned grants separate 40 (by decide)).trans image.fetch1
    · simpa using (prologue_fetch base s aligned frameAligned grants separate 44 (by decide)).trans image.fetch2
    · simpa using (prologue_fetch base s aligned frameAligned grants separate 48 (by decide)).trans image.fetch3
    · simpa using (prologue_fetch base s aligned frameAligned grants separate 52 (by decide)).trans image.fetch4
    · simpa using (prologue_fetch base s aligned frameAligned grants separate 56 (by decide)).trans image.fetch5
    · simpa using (prologue_fetch base s aligned frameAligned grants separate 60 (by decide)).trans image.finalPair
    · simpa using (prologue_fetch base s aligned frameAligned grants separate 64 (by decide)).trans image.ret
end Quic.TlsHash.ARM64
