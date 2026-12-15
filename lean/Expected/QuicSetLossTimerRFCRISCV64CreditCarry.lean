import Expected.QuicSetLossTimerRFCRISCV64Fetched

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

def CreditCarryExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base sent total : Word) (s : RAMMachine),
    s.regs.get? .PC = some (base + 120) →
    s.regs.get? .x5 = some sent →
    s.regs.get? .x6 = some total →
    Sail.BitVec.access (base + 120) 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run s = .ok true s →
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s →
    InitialFetchGranules mapping s (base + 120) (halfword 120) (halfword 122) →
    ∃ t, Fetched base s [(base + 120, none, none)] t ∧
      t = put (put (put s .nextPC (base + 124)) .x29 (if total.toNat < sent.toNat then 1 else 0)) .PC (base + 124)

end Quic.SetLossTimer.RFC9002.RISCV64
