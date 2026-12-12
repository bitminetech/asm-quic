import Expected.QuicIdleResetRISCV64Read

noncomputable section

namespace Quic.IdleReset.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def thresholdWord : Word := 0x4189374bc6a7ef

def thresholdTrace (c : Invocation) (start : Nat) : List Quic.PTOPeriodUncapped.Event :=
  (List.range 6).map fun i => (address c.base (4 * (start + i)), none, none)

def ThresholdExpected : Prop :=
  ∀ c, Entry c → ∀ s start, start = 8 ∨ start = 54 →
    Frame c s → s.regs.get? .PC = some (address c.base (4 * start)) →
    ∃ t, Fetched s (thresholdTrace c start) t ∧ Frame c t ∧ t.mem = s.mem ∧
      t.regs.get? .PC = some (address c.base (4 * (start + 6))) ∧
      t.regs.get? .x7 = some thresholdWord ∧
      ∀ reg, reg ≠ .PC → reg ≠ .nextPC → reg ≠ .x7 → t.regs.get? reg = s.regs.get? reg

end Quic.IdleReset.RISCV64
