import Expected.QuicSetLossTimerRFCRISCV64ABI
import Expected.QuicSetLossTimerRFCRISCV64Access

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

def TimerObservedExpected : Prop :=
  ∀ (base stack conn clock : Word) (cfg : Inputs) (s : RAMMachine),
    s.regs.get? .PC = some base →
    s.regs.get? .x2 = some stack → s.regs.get? .x10 = some conn → s.regs.get? .x11 = some clock →
    ABIExecutionAccess base stack conn clock cfg s →
    ∀ lease : MemoryLease (stack - 64) conn clock,
    ∃ events t out,
      LinkedFetched base s events t ∧ TimerSchedule base (stack - 64) conn clock cfg events ∧
      (∀ event ∈ events, BoundedEvent (stack - 64) conn clock event ∧ AccessWithin lease event) ∧
      t.regs.get? .PC = s.regs.get? .x1 ∧ t.regs.get? .x2 = some stack ∧
      t.regs.get? .x10 = some (reference cfg).1 ∧
      (∀ i : Fin 5, readSavedRegister t i = readSavedRegister s i) ∧
      (∀ i, i < 8 → t.mem[ByteAddress out i]? = some (((reference cfg).2 >>> (8 * i)).setWidth 8))

end Quic.SetLossTimer.RFC9002.RISCV64
