import Expected.QuicRangesRemoveRISCV64Fetch

noncomputable section
namespace Quic.RangesRemove.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def executeExpanded : instruction → SailM ExecutionResult
  | .LOAD (imm, src, dst, signed, size) => execute_LOAD imm src dst signed size
  | .STORE (imm, src, dst, size) => execute_STORE imm src dst size
  | .ITYPE (imm, src, dst, .ADDI) => execute_ITYPE imm src dst .ADDI
  | .RTYPE (rhs, lhs, dst, .ADD) => execute_RTYPE rhs lhs dst .ADD
  | .SHIFTIOP (imm, src, dst, .SLLI) => execute_SHIFTIOP imm src dst .SLLI
  | .BTYPE (off, rhs, lhs, .BLTU) => execute_BTYPE off rhs lhs .BLTU
  | .BTYPE (off, rhs, lhs, .BGEU) => execute_BTYPE off rhs lhs .BGEU
  | .JAL (off, dst) => execute_JAL off dst
  | .JALR (off, src, dst) => execute_JALR off src dst
  | _ => pure (.Illegal_Instruction ())

def retire : SailM Bool := retireFetched (fun instr => executeExpanded (expand instr))

def readSite : Nat → Option (Nat × Register × Register × Address)
  | 4 => some (2, .x11, .x12, 0)
  | 6 => some (2, .x11, .x13, 8)
  | 34 => some (4, .x17, .x13, 0)
  | 42 => some (4, .x17, .x13, 8)
  | _ => none

def ReadExpected : Prop :=
  ∀ (mapping : LinuxMapping) (m : RAMMachine) (pc pointer : Address) (offset width : Nat)
      (src dst : Register) (off : Address)
      (srcType : RegisterType src = Address) (dstType : RegisterType dst = Address),
    readSite offset = some (width, src, dst, off) →
    m.regs.get? .PC = some pc →
    Sail.BitVec.access pc 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run m = .ok true m →
    (currentlyEnabled .Ext_Zicfilp).run m = .ok false m →
    InitialFetchGranules mapping m pc (halfword offset) (halfword (offset + 2)) →
    let s := put m .nextPC (pc + BitVec.ofNat 64 width)
    s.regs.get? src = some (cast srcType.symm pointer) →
    (transform_effective_address (.Virtaddr (pointer + off)) (.Load .Data)).run s =
      .ok (.Virtaddr (pointer + off)) s →
    (∃ status mode, s.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
      s.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run s = .ok mode s) →
    OrdinaryRead mapping s (pointer + off) 8 (.Load .Data) →
    (pointer + off).toNat % 8 = 0 →
    retire.run m = .ok true
      (put (put s dst (cast dstType.symm (mappedBytes mapping (pointer + off) 8))) .PC
        (pc + BitVec.ofNat 64 width))

def ByteReadExpected : Prop :=
  ∀ (mapping : LinuxMapping) (m : RAMMachine) (pc pointer : Address),
    m.regs.get? .PC = some pc →
    Sail.BitVec.access pc 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run m = .ok true m →
    (currentlyEnabled .Ext_Zicfilp).run m = .ok false m →
    InitialFetchGranules mapping m pc (halfword 0) (halfword 2) →
    let s := put m .nextPC (pc + 4)
    s.regs.get? .x10 = some pointer →
    (transform_effective_address (.Virtaddr pointer) (.Load .Data)).run s =
      .ok (.Virtaddr pointer) s →
    (∃ status mode, s.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
      s.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run s = .ok mode s) →
    OrdinaryRead mapping s pointer 1 (.Load .Data) →
    retire.run m = .ok true
      (put (put s .x14 ((mappedBytes mapping pointer 1).zeroExtend 64)) .PC (pc + 4))

end Quic.RangesRemove.RISCV64
