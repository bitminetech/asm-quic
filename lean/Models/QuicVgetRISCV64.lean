import Models.RISCV64WordRAM

noncomputable section
namespace Quic.Vget.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def imageBytes : List (BitVec 8) :=
  [0x9c, 0x61, 0x9d, 0xcb, 0x83, 0x46, 0x05, 0x00, 0x13, 0xd7, 0x66, 0x00,
   0x05, 0x48, 0x33, 0x17, 0xe8, 0x00, 0x63, 0xe3, 0xe7, 0x02, 0x18, 0xe2,
   0x93, 0xf7, 0xf6, 0x03, 0x63, 0x7b, 0xe8, 0x00, 0xb3, 0x08, 0x05, 0x01,
   0x83, 0xc8, 0x08, 0x00, 0xa2, 0x07, 0xb3, 0xe7, 0x17, 0x01, 0x05, 0x08,
   0xf5, 0xb7, 0x1c, 0xe6, 0x01, 0x45, 0x82, 0x80, 0x09, 0x45, 0x82, 0x80]

def sites : List Nat := [0, 2, 4, 8, 12, 14, 18, 22, 24, 28, 32, 36, 40, 42, 46, 48, 50, 52, 54, 56, 58]

def halfword (offset : Nat) : BitVec 16 :=
  imageBytes[offset + 1]! ++ imageBytes[offset]!

/-- The generated Sail expansions of the compressed forms reached in this leaf. -/
def expand (inst : instruction) : instruction :=
  let result := match inst with
    | .C_LD (imm, src, dst) => execute_C_LD imm src dst
    | .C_SD (imm, src, dst) => execute_C_SD imm src dst
    | .C_LI (imm, dst) => execute_C_LI imm dst
    | .C_ADDI (imm, dst) => execute_C_ADDI imm dst
    | .C_SLLI (imm, dst) => execute_C_SLLI imm dst
    | .C_J offset => execute_C_J offset
    | .C_BEQZ (offset, src) => execute_C_BEQZ offset src
    | .C_JR src => execute_C_JR src
    | _ => .Illegal_Instruction ()
  match result with
  | .ExecuteAs expanded => expanded
  | _ => inst

/-- Dispatch the scalar instruction families in the frozen image. -/
def executeExpanded : instruction → SailM ExecutionResult
  | .LOAD (imm, src, dst, signed, size) => execute_LOAD imm src dst signed size
  | .STORE (imm, src, dst, size) => execute_STORE imm src dst size
  | .ITYPE (imm, src, dst, .ADDI) => execute_ITYPE imm src dst .ADDI
  | .ITYPE (imm, src, dst, .ANDI) => execute_ITYPE imm src dst .ANDI
  | .BTYPE (offset, rhs, lhs, .BLTU) => execute_BTYPE offset rhs lhs .BLTU
  | .BTYPE (offset, rhs, lhs, .BGEU) => execute_BTYPE offset rhs lhs .BGEU
  | .BTYPE (offset, rhs, lhs, .BEQ) => execute_BTYPE offset rhs lhs .BEQ
  | .SHIFTIOP (imm, src, dst, .SRLI) => execute_SHIFTIOP imm src dst .SRLI
  | .SHIFTIOP (imm, src, dst, .SLLI) => execute_SHIFTIOP imm src dst .SLLI
  | .RTYPE (rhs, lhs, dst, .SLL) => execute_RTYPE rhs lhs dst .SLL
  | .RTYPE (rhs, lhs, dst, .OR) => execute_RTYPE rhs lhs dst .OR
  | .RTYPE (rhs, lhs, dst, .ADD) => execute_RTYPE rhs lhs dst .ADD
  | .JAL (offset, dst) => execute_JAL offset dst
  | .JALR (offset, src, dst) => execute_JALR offset src dst
  | _ => pure (.Illegal_Instruction ())

def executeSite (inst : instruction) : SailM ExecutionResult :=
  executeExpanded (expand inst)

end Quic.Vget.RISCV64
