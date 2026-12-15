import Expected.QuicSetLossTimerRFCRISCV64Fetched

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

def StackReleaseExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base stack : Word) (s : RAMMachine),
    s.regs.get? .PC = some (base + 344) →
    s.regs.get? .x2 = some stack →
    Sail.BitVec.access (base + 344) 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run s = .ok true s →
    InitialFetchGranules mapping s (base + 344) (halfword 344) (halfword 346) →
    ∃ t, Fetched base s [(base + 344, none, none)] t ∧
      t = put (put (put s .nextPC (base + 346)) .x2 (stack + 64)) .PC (base + 346)

end Quic.SetLossTimer.RFC9002.RISCV64
