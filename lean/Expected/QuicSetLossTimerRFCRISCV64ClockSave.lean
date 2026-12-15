import Expected.QuicSetLossTimerRFCRISCV64Stack

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

def ClockSaveExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base sp value physical : Word) (s : RAMMachine),
    let pc := base + 14
    let next := base + 16
    let stage := put s .nextPC next
    s.regs.get? .PC = some pc →
    s.regs.get? .x2 = some sp →
    (rX_bits (.Regidx (11))).run stage = .ok value stage →
    Sail.BitVec.access pc 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run s = .ok true s →
    InitialFetchGranules mapping s pc (halfword 14) (halfword 16) →
    OrdinaryWordWrite stage (sp + 40) physical →
    (sp + 40).toNat % 8 = 0 →
    ∃ t, Fetched base s [(pc, none, some (sp + 40, 8))] t ∧
      t = put (patchWord stage physical value) .PC next

end Quic.SetLossTimer.RFC9002.RISCV64
