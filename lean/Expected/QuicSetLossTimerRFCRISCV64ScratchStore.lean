import Expected.QuicSetLossTimerRFCRISCV64Stack

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

def scratchSite (i : Fin 4) : Nat := [22, 140, 186, 284][i.val]'(by exact i.isLt)

def ScratchStoreExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base sp value physical : Word) (s : RAMMachine) (i : Fin 4),
    let pc := base + BitVec.ofNat 64 (scratchSite i)
    let next := base + BitVec.ofNat 64 (scratchSite i + 2)
    let stage := put s .nextPC next
    s.regs.get? .PC = some pc →
    s.regs.get? .x2 = some sp →
    (rX_bits (.Regidx (11))).run stage = .ok value stage →
    Sail.BitVec.access pc 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run s = .ok true s →
    InitialFetchGranules mapping s pc (halfword (scratchSite i)) (halfword (scratchSite i + 2)) →
    OrdinaryWordWrite stage (sp + 48) physical →
    (sp + 48).toNat % 8 = 0 →
    ∃ t, Fetched base s [(pc, none, some (sp + 48, 8))] t ∧
      t = put (patchWord stage physical value) .PC next

end Quic.SetLossTimer.RFC9002.RISCV64
