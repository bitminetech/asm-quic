import Expected.QuicSetLossTimerRISCV64

noncomputable section

namespace Quic.SetLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

def StackReleaseExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base stack : Word) (s : RAMMachine),
    s.regs.get? .PC = some (base + 260) →
    s.regs.get? .x2 = some stack →
    Sail.BitVec.access (base + 260) 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run s = .ok true s →
    InitialFetchGranules mapping s (base + 260) (halfword 260) (halfword 262) →
    ∃ t, Fetched base s [(base + 260, none, none)] t ∧
      t = put (put (put s .nextPC (base + 262)) .x2 (stack + 64)) .PC (base + 262)

end Quic.SetLossTimer.RISCV64
