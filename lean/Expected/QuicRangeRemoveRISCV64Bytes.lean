import Expected.QuicRangeRemoveRISCV64Call

noncomputable section
namespace Quic.RangeRemove.RISCV64
open Quic.RISCV64.LinuxRAM

def bytes (s : RAMMachine) : ByteMemory :=
  fun address => UInt8.ofBitVec ((s.mem[address]?).getD 0)

def physicalSpace (c : RunContext) : Nat := (c.physical c.space).toNat

structure LinearState (c : RunContext) : Prop where
  virtualFits : c.space.toNat + spaceSize ≤ 2^64
  physicalFits : physicalSpace c + spaceSize ≤ 2^64
  contiguous : ∀ off, off < spaceSize →
    c.physical (c.space + BitVec.ofNat 64 off) = c.physical c.space + BitVec.ofNat 64 off

def BytesExpected : Prop :=
  ∀ c, LinearState c →
    bytes (callRAM c) = memoryAfter (bytes c.initial) (physicalSpace c) (count c).toNat (index c).toNat

end Quic.RangeRemove.RISCV64
