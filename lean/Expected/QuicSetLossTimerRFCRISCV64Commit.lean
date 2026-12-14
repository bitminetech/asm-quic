import Expected.QuicSetLossTimerRFCRISCV64Stack

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

def CommitExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base conn value physical : Word) (s : RAMMachine),
    let pc := base + 328
    let next := base + 332
    let stage := put s .nextPC next
    s.regs.get? .PC = some pc →
    s.regs.get? .x31 = some (conn + 2047) →
    (rX_bits (.Regidx 19)).run stage = .ok value stage →
    Sail.BitVec.access pc 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run s = .ok true s →
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s →
    InitialFetchGranules mapping s pc (halfword 328) (halfword 330) →
    OrdinaryWordWrite stage (conn + 2304) physical →
    (conn + 2304).toNat % 8 = 0 →
    ∃ t, Fetched base s [(pc, none, some (conn + 2304, 8))] t ∧
      t = put (patchWord stage physical value) .PC next

end Quic.SetLossTimer.RFC9002.RISCV64
