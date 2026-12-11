import Expected.QuicRangesRemoveRISCV64Call

noncomputable section
namespace Quic.RangesRemove.RISCV64
open Quic.RISCV64.LinuxRAM

def bytes (s : RAMMachine) : ByteMemory :=
  fun address => UInt8.ofBitVec ((s.mem[address]?).getD 0)

def physicalSpace (c : RunContext) : Nat := (c.physical c.space).toNat

structure LinearState (c : RunContext) : Prop where
  virtualFits : c.space.toNat + listSize (capacity c).toNat ≤ 2^64
  physicalFits : physicalSpace c + listSize (capacity c).toNat ≤ 2^64
  contiguous : ∀ off, off < listSize (capacity c).toNat →
    c.physical (c.space + BitVec.ofNat 64 off) = c.physical c.space + BitVec.ofNat 64 off

def BytesExpected : Prop :=
  ∀ c, LinearState c →
    bytes (callRAM c) = byteAfter (bytes c.initial) (physicalSpace c) (index c).toNat (capacity c).toNat

end Quic.RangesRemove.RISCV64
