import Expected.QuicSetLossTimerRFCRISCV64Fetched

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

def CreditRxAddressExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base conn : Word) (s : RAMMachine),
    s.regs.get? .PC = some (base + 90) →
    s.regs.get? .x9 = some conn →
    Sail.BitVec.access (base + 90) 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run s = .ok true s →
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s →
    InitialFetchGranules mapping s (base + 90) (halfword 90) (halfword 92) →
    ∃ t, Fetched base s [(base + 90, none, none)] t ∧
      t = put (put (put s .nextPC (base + 94)) .x31 (conn + 2047)) .PC (base + 94)

end Quic.SetLossTimer.RFC9002.RISCV64
