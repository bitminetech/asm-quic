import Models.QuicDropSpaceRecordsRISCV64
import Models.RISCV64WordRAM

noncomputable section
namespace Quic.DropSpaceRecords.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

/-- Dispatch the generated Sail integer semantics used in the prologue.
    The compressed instructions expand to the generated scalar instruction. -/
def executePrologue (inst : instruction) : SailM ExecutionResult :=
  let expanded := match inst with
    | .C_ADDI16SP x => execute_C_ADDI16SP x
    | .C_SDSP (off,src) => execute_C_SDSP off src
    | _ => .ExecuteAs inst
  match expanded with
  | .ExecuteAs (.ITYPE (imm,src,dst,.ADDI)) => execute_ITYPE imm src dst .ADDI
  | .ExecuteAs (.STORE (imm,src,base,8)) => execute_STORE imm src base 8
  | .ExecuteAs (.JAL (imm,dst)) => execute_JAL imm dst
  | _ => pure (.Illegal_Instruction ())

def frameStack (original : Address) : Address := original - 128

def afterAllocation (s : RAMMachine) (pc sp : Address) : RAMMachine :=
  put (put (put s .nextPC (pc+2)) .x2 (frameStack sp)) .PC (pc+2)

def AllocationExpected : Prop :=
  ∀ (mapping : LinuxMapping) (s : RAMMachine) (pc sp : Address),
    s.regs.get? .PC = some pc → s.regs.get? .x2 = some sp →
    Sail.BitVec.access pc 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run s = .ok true s →
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s →
    InitialFetchGranules mapping s pc (halfword 0) (halfword 2) →
    (retireFetched executePrologue).run s = .ok true (afterAllocation s pc sp)

def saveRegister (slot : Fin 13) : BitVec 5 :=
  ([1,8,9,18,19,20,21,22,23,24,25,26,27] : List (BitVec 5))[slot.val]

def saveOffset (slot : Fin 13) : Nat := 2+2*slot.val

def saveSlot (sp : Address) (slot : Fin 13) : Address := sp + BitVec.ofNat 64 (8*slot.val)

def afterSave (s : RAMMachine) (pc physical value : Address) : RAMMachine :=
  put (patchWord (put s .nextPC (pc+2)) physical value) .PC (pc+2)

def SaveExpected : Prop :=
  ∀ (mapping : LinuxMapping) (s : RAMMachine) (pc sp physical value : Address) (slot : Fin 13),
    let off := saveOffset slot
    let stage := put s .nextPC (pc+2)
    s.regs.get? .PC = some pc →
    Sail.BitVec.access pc 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run s = .ok true s →
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s →
    InitialFetchGranules mapping s pc (halfword off) (halfword (off+2)) →
    stage.regs.get? .x2 = some sp →
    (rX_bits (.Regidx (saveRegister slot))).run stage = .ok value stage →
    (saveSlot sp slot).toNat % 8 = 0 →
    OrdinaryWordWrite stage (saveSlot sp slot) physical →
    (retireFetched executePrologue).run s = .ok true (afterSave s pc physical value)

end Quic.DropSpaceRecords.RISCV64
