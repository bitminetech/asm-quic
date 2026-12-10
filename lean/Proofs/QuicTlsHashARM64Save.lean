import Proofs.QuicTlsHashARM64Frame
import Std.Tactic.BVDecide
namespace Quic.TlsHash.ARM64
open Arm64
set_option maxRecDepth 10000 in
theorem word_roundtrip (m : Memory) (a x : BitVec 64) : (m.write64 a x).read64 a = x := by
  simp [Memory.write64, Memory.read64, Memory.write8, Memory.read8]
  simp only [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 56 = 48 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 48 = 40 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 40 = 32 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 32 = 24 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 24 = 16 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 16 = 8 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 8 = 0 + 8), BitVec.extractLsb'_eq_self]

theorem save_link_first (base : BitVec 64) (s : State) (aligned : s.spAligned = true)
    (left : s.mem.canWrite (s.sp - 96#64) 8 = true)
    (right : s.mem.canWrite (s.sp - 96#64 + 8) 8 = true) :
    let t := (program base).evalInst (.stp .W64 (.gpr 29) .lr (.PreIndex .sp (-96))) s
    t.sp = s.sp - 96 ∧ t.mem.read64 (t.sp + 8) = s.readReg64 .lr ∧
      t.readReg64 .x0 = s.readReg64 .x0 := by
  rw [save_first base s aligned left right]
  simp [savePair, State.advancePC, State.writeReg64, State.readReg64, State.setMem,
    RegFile.read, word_roundtrip]
end Quic.TlsHash.ARM64
