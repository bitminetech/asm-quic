import Expected.QuicIdleResetRISCV64Entry

noncomputable section

namespace Quic.IdleReset.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

def inputTrace (c : Invocation) : List Quic.PTOPeriodUncapped.Event :=
  [(address c.base 20, none, none),
   (address c.base 24, some (c.conn + localOffset,8), none),
   (address c.base 28, some (c.conn + peerOffset,8), none)]

def ReadExpected : Prop :=
  ∀ c, Entry c → ∀ s, Frame c s → s.regs.get? .PC = some (address c.base 20) →
    s.regs.get? .x10 = some c.conn →
    ∃ t, Fetched s (inputTrace c) t ∧ Frame c t ∧ t.mem = s.mem ∧
      t.regs.get? .PC = some (address c.base 32) ∧
      t.regs.get? .x5 = some (inputs c).localUs ∧ t.regs.get? .x6 = some (inputs c).peerMs ∧
      t.regs.get? .x10 = some c.conn ∧ t.regs.get? .x2 = s.regs.get? .x2

end Quic.IdleReset.RISCV64
