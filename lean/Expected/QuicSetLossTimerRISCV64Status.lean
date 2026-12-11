import Expected.QuicSetLossTimerRISCV64

noncomputable section

namespace Quic.SetLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

def StatusExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base : Word) (s : RAMMachine),
    s.regs.get? .PC = some (base + 248) →
    Sail.BitVec.access (base + 248) 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run s = .ok true s →
    InitialFetchGranules mapping s (base + 248) (halfword 248) (halfword 250) →
    ∃ t, Fetched base s [(base + 248, none, none)] t ∧
      t = put (put (put s .nextPC (base + 250)) .x10 0) .PC (base + 250)

end Quic.SetLossTimer.RISCV64
