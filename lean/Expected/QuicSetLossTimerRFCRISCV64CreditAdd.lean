import Expected.QuicSetLossTimerRFCRISCV64Fetched

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

def CreditAddExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base conn : Word) (s : RAMMachine),
    s.regs.get? .PC = some (base + 116) →
    s.regs.get? .x5 = some conn →
    Sail.BitVec.access (base + 116) 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run s = .ok true s →
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s →
    InitialFetchGranules mapping s (base + 116) (halfword 116) (halfword 118) →
    ∃ t, Fetched base s [(base + 116, none, none)] t ∧
      t = put (put (put s .nextPC (base + 120)) .x6 (conn + 1200)) .PC (base + 120)

end Quic.SetLossTimer.RFC9002.RISCV64
