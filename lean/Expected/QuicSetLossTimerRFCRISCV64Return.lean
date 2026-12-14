import Expected.QuicSetLossTimerRFCRISCV64Fetched

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

def ReturnExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base continuation : Word) (s : RAMMachine),
    let pc := base + 346
    let stage := put s .nextPC (pc + 2)
    s.regs.get? .PC = some pc →
    s.regs.get? .x1 = some continuation →
    Sail.BitVec.access pc 0 = 0#1 →
    Sail.BitVec.access continuation 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run s = .ok true s →
    (currentlyEnabled .Ext_Zca).run stage = .ok true stage →
    (currentlyEnabled .Ext_Zicfilp).run stage = .ok false stage →
    InitialFetchGranules mapping s pc (halfword 346) 0x0013 →
    ∃ t, Fetched base s [(pc, none, none)] t ∧
      t = put (put stage .nextPC continuation) .PC continuation

end Quic.SetLossTimer.RFC9002.RISCV64
