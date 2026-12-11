import Models.QuicRingTidyRVScan
import Expected.QuicRingTidyContract

noncomputable section
namespace Quic.RingTidy.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def ScanExecutionExpected : Prop :=
  ∀ (mapping : LinuxMapping) (initial s : RAMMachine) (base ring capacity head count : Address),
    ScanPlatform mapping initial base ring capacity →
    ScanFrame initial s →
    s.regs.get? .PC = some (scanPC base 6) →
    s.regs.get? .x11 = some ring →
    s.regs.get? .x12 = some capacity →
    s.regs.get? .x13 = some head →
    s.regs.get? .x14 = some count →
    head.toNat < capacity.toNat →
    let refHead := nextHead (mappedLive mapping ring) capacity.toNat head.toNat count.toNat
    let refCount := nextCount (mappedLive mapping ring) capacity.toNat head.toNat count.toNat
    ∃ steps after, (scanLoop base (count.toNat + 1)).run s = .ok (some steps) after ∧
      steps ≤ 12 * count.toNat + 7 ∧ ScanFrame initial after ∧
      after.regs.get? .PC = some (scanPC base 34) ∧
      after.regs.get? .x13 = some (BitVec.ofNat 64 refHead) ∧
      after.regs.get? .x14 = some (BitVec.ofNat 64 refCount)

end Quic.RingTidy.RISCV64
