import Expected.QuicSetLossTimerRISCV64

noncomputable section

namespace Quic.SetLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

def CommitAddressExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base conn : Word) (s : RAMMachine),
    s.regs.get? .PC = some (base + 240) →
    s.regs.get? .x9 = some conn →
    Sail.BitVec.access (base + 240) 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run s = .ok true s →
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s →
    InitialFetchGranules mapping s (base + 240) (halfword 240) (halfword 242) →
    ∃ t, Fetched base s [(base + 240, none, none)] t ∧
      t = put (put (put s .nextPC (base + 244)) .x31 (conn + 2047)) .PC (base + 244)

end Quic.SetLossTimer.RISCV64
