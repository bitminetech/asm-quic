import Expected.QuicSetLossTimerRFCRISCV64Fetched

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

def StatusExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base : Word) (s : RAMMachine),
    s.regs.get? .PC = some (base + 332) →
    Sail.BitVec.access (base + 332) 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run s = .ok true s →
    InitialFetchGranules mapping s (base + 332) (halfword 332) (halfword 334) →
    ∃ t, Fetched base s [(base + 332, none, none)] t ∧
      t = put (put (put s .nextPC (base + 334)) .x10 0) .PC (base + 334)

end Quic.SetLossTimer.RFC9002.RISCV64
