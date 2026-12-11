import Expected.QuicSetLossTimerRISCV64CommitBlock
import Expected.QuicSetLossTimerRISCV64RestoreTail

noncomputable section

namespace Quic.SetLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word Event)

def finishTrace (base conn sp : Word) : List Event :=
  [(base + 240, none, none), (base + 244, none, some (conn + 2304, 8)),
    (base + 248, none, none)] ++ restoreTailTrace base sp

def EpilogueExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base conn sp value physical : Word) (s : RAMMachine),
    let addressed := commitAddressState s base conn
    let written := commitMemoryState addressed base physical value
    let storeStage := put addressed .nextPC (base + 248)
    let start := statusState written base
    let loaded := beforeRestore mapping base sp 5 start
    let released := put (put (put loaded .nextPC (base + 262)) .x2 (sp + 64)) .PC (base + 262)
    let stage := put released .nextPC (base + 262 + 2)
    let jump := mappedBytes mapping (stackSlot sp 0) 8
    s.regs.get? .PC = some (base + 240) →
    s.regs.get? .x9 = some conn →
    s.regs.get? .x19 = some value →
    s.regs.get? .x2 = some sp →
    (∀ off : Fin 3, Sail.BitVec.access (base + [240, 244, 248][off.val]'(by exact off.isLt)) 0 = 0#1) →
    (currentlyEnabled .Ext_Zca).run s = .ok true s →
    (currentlyEnabled .Ext_Zca).run addressed = .ok true addressed →
    (currentlyEnabled .Ext_Zca).run written = .ok true written →
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s →
    (currentlyEnabled .Ext_Zicfilp).run addressed = .ok false addressed →
    InitialFetchGranules mapping s (base + 240) (halfword 240) (halfword 242) →
    InitialFetchGranules mapping addressed (base + 244) (halfword 244) (halfword 246) →
    InitialFetchGranules mapping written (base + 248) (halfword 248) (halfword 250) →
    OrdinaryWordWrite storeStage (conn + 2304) physical →
    (conn + 2304).toNat % 8 = 0 →
    (∀ i : Fin 5, RestoreLease mapping base sp (beforeRestore mapping base sp i.val start) i) →
    Sail.BitVec.access (base + 260) 0 = 0#1 →
    Sail.BitVec.access (base + 262) 0 = 0#1 →
    Sail.BitVec.access jump 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run loaded = .ok true loaded →
    (currentlyEnabled .Ext_Zca).run released = .ok true released →
    (currentlyEnabled .Ext_Zca).run stage = .ok true stage →
    (currentlyEnabled .Ext_Zicfilp).run stage = .ok false stage →
    InitialFetchGranules mapping loaded (base + 260) (halfword 260) (halfword 262) →
    InitialFetchGranules mapping released (base + 262) (halfword 262) 0x0013 →
    ∃ t, Fetched base s (finishTrace base conn sp) t ∧
      t = put (put stage .nextPC jump) .PC jump ∧
      t.regs.get? .PC = some jump ∧ t.regs.get? .x1 = some jump ∧
      t.regs.get? .x2 = some (sp + 64) ∧
      t.regs.get? .x18 = some (mappedBytes mapping (stackSlot sp 1) 8) ∧
      t.regs.get? .x19 = some (mappedBytes mapping (stackSlot sp 2) 8) ∧
      t.regs.get? .x20 = some (mappedBytes mapping (stackSlot sp 3) 8) ∧
      t.regs.get? .x9 = some (mappedBytes mapping (stackSlot sp 4) 8) ∧
      t.regs.get? .x10 = some 0 ∧ t.mem = (patchWord s physical value).mem

end Quic.SetLossTimer.RISCV64
