import Expected.QuicSetLossTimerRFCRISCV64Fetched

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

def CreditTxAddressExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base conn : Word) (s : RAMMachine),
    s.regs.get? .PC = some (base + 108) →
    s.regs.get? .x9 = some conn →
    Sail.BitVec.access (base + 108) 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run s = .ok true s →
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s →
    InitialFetchGranules mapping s (base + 108) (halfword 108) (halfword 110) →
    ∃ t, Fetched base s [(base + 108, none, none)] t ∧
      t = put (put (put s .nextPC (base + 112)) .x31 (conn + 2047)) .PC (base + 112)

end Quic.SetLossTimer.RFC9002.RISCV64
