import Expected.QuicSetLossTimerRFCRISCV64Fetched

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

def CreditFactorExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base : Word) (s : RAMMachine),
    s.regs.get? .PC = some (base + 98) →
    Sail.BitVec.access (base + 98) 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run s = .ok true s →
    InitialFetchGranules mapping s (base + 98) (halfword 98) (halfword 100) →
    ∃ t, Fetched base s [(base + 98, none, none)] t ∧
      t = put (put (put s .nextPC (base + 100)) .x6 (3)) .PC (base + 100)

end Quic.SetLossTimer.RFC9002.RISCV64
