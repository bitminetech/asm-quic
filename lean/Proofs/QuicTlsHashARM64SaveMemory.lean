import Proofs.QuicTlsHashARM64Save
namespace Quic.TlsHash.ARM64
open Arm64

theorem write64_outside (m : Memory) (p a x : BitVec 64)
    (outside : ∀ i < 8, a ≠ p + BitVec.ofNat 64 i) :
    (m.write64 p x).cells a = m.cells a := by
  have h0 : a ≠ p := by simpa using outside 0 (by decide)
  have h1 := outside 1 (by decide)
  have h2 := outside 2 (by decide)
  have h3 := outside 3 (by decide)
  have h4 := outside 4 (by decide)
  have h5 := outside 5 (by decide)
  have h6 := outside 6 (by decide)
  have h7 := outside 7 (by decide)
  simp [Memory.write64, Memory.write8, h0, h1, h2, h3, h4, h5, h6, h7]

theorem save_pair_outside (s : State) (p q : BitVec 64) (a b : Reg)
    (first : ∀ i < 8, q ≠ p + BitVec.ofNat 64 i)
    (second : ∀ i < 8, q ≠ p + 8 + BitVec.ofNat 64 i) :
    (savePair s p a b).mem.cells q = s.mem.cells q := by
  unfold savePair
  change ((s.mem.write64 p (s.readReg64 a)).write64 (p + 8) (s.readReg64 b)).cells q = _
  rw [write64_outside _ _ _ _ second, write64_outside _ _ _ _ first]

theorem save_first_outside (base : BitVec 64) (s : State) (q : BitVec 64)
    (aligned : s.spAligned = true) (left : s.mem.canWrite (s.sp - 96) 8 = true)
    (right : s.mem.canWrite (s.sp - 96 + 8) 8 = true)
    (first : ∀ i < 8, q ≠ s.sp - 96 + BitVec.ofNat 64 i)
    (second : ∀ i < 8, q ≠ s.sp - 96 + 8 + BitVec.ofNat 64 i) :
    ((program base).evalInst (.stp .W64 (.gpr 29) .lr (.PreIndex .sp (-96))) s).mem.cells q = s.mem.cells q := by
  rw [save_first base s aligned left right]
  exact save_pair_outside s (s.sp - 96) q (.gpr 29) .lr first second

theorem save_other_outside (base : BitVec 64) (s : State) (off q : BitVec 64) (a b : Reg)
    (aligned : s.spAligned = true) (left : s.mem.canWrite (s.sp + off) 8 = true)
    (right : s.mem.canWrite (s.sp + off + 8) 8 = true)
    (first : ∀ i < 8, q ≠ s.sp + off + BitVec.ofNat 64 i)
    (second : ∀ i < 8, q ≠ s.sp + off + 8 + BitVec.ofNat 64 i) :
    (saveOther base s off a b).mem.cells q = s.mem.cells q := by
  unfold saveOther
  rw [save_offset base s off a b aligned left right]
  exact save_pair_outside s (s.sp + off) q a b first second
end Quic.TlsHash.ARM64
