import Expected.QuicSetLossTimerRFCRISCV64Fetched

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

def AckSentinelExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base : Word) (s : RAMMachine),
    s.regs.get? .PC = some (base + 274) →
    Sail.BitVec.access (base + 274) 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run s = .ok true s →
    InitialFetchGranules mapping s (base + 274) (halfword 274) (halfword 276) →
    ∃ t, Fetched base s [(base + 274, none, none)] t ∧
      t = put (put (put s .nextPC (base + 276)) .x6 (-1)) .PC (base + 276)

end Quic.SetLossTimer.RFC9002.RISCV64
