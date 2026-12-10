import Models.RISCV64WordRAM
import Requirements.QuicCCAcked

noncomputable section
namespace Quic.CCAcked.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def bytes : List UInt8 :=
  [0x83, 0xb5, 0x05, 0x00, 0x83, 0x36, 0x05, 0x01, 0x63, 0xf0, 0xb6, 0x06,
   0x03, 0x36, 0x06, 0x00, 0x83, 0x36, 0x05, 0x00, 0x03, 0x37, 0x85, 0x00,
   0x63, 0xe2, 0xe6, 0x04, 0x63, 0x8a, 0x06, 0x04, 0x13, 0x07, 0x00, 0x4b,
   0xb3, 0x37, 0xe6, 0x02, 0x63, 0x94, 0x07, 0x04, 0x33, 0x06, 0xe6, 0x02,
   0x13, 0x07, 0x00, 0x04, 0x93, 0x07, 0x00, 0x00, 0x13, 0x07, 0xf7, 0xff,
   0x93, 0x97, 0x17, 0x00, 0x33, 0x58, 0xe6, 0x00, 0x63, 0x68, 0xd8, 0x00,
   0x33, 0x98, 0xe6, 0x00, 0x33, 0x06, 0x06, 0x41, 0x93, 0x87, 0x17, 0x00,
   0xe3, 0x12, 0x07, 0xfe, 0x13, 0x86, 0x07, 0x00, 0x33, 0x86, 0xc6, 0x00,
   0x63, 0x68, 0xd6, 0x00, 0x23, 0x30, 0xc5, 0x00, 0x13, 0x05, 0x00, 0x00,
   0x67, 0x80, 0x00, 0x00, 0x13, 0x05, 0x20, 0x00, 0x67, 0x80, 0x00, 0x00]

def offsets : List Nat := (List.range 30).map (4 * ·)

/-- The exact image uses these integer constructors. Dispatch each to its
generated Sail handler and reject every other constructor. -/
def executeSite : instruction → SailM ExecutionResult
  | .ITYPE (imm, rs, rd, .ADDI) => execute_ITYPE imm rs rd .ADDI
  | .LOAD (imm, rs, rd, false, 8) => execute_LOAD imm rs rd false 8
  | .STORE (imm, rs, rd, 8) => execute_STORE imm rs rd 8
  | .BTYPE (imm, rs1, rs2, .BGEU) => execute_BTYPE imm rs1 rs2 .BGEU
  | .BTYPE (imm, rs1, rs2, .BLTU) => execute_BTYPE imm rs1 rs2 .BLTU
  | .BTYPE (imm, rs1, rs2, .BEQ) => execute_BTYPE imm rs1 rs2 .BEQ
  | .BTYPE (imm, rs1, rs2, .BNE) => execute_BTYPE imm rs1 rs2 .BNE
  | .RTYPE (rs2, rs1, rd, .ADD) => execute_RTYPE rs2 rs1 rd .ADD
  | .RTYPE (rs2, rs1, rd, .SUB) => execute_RTYPE rs2 rs1 rd .SUB
  | .RTYPE (rs2, rs1, rd, .SLL) => execute_RTYPE rs2 rs1 rd .SLL
  | .RTYPE (rs2, rs1, rd, .SRL) => execute_RTYPE rs2 rs1 rd .SRL
  | .SHIFTIOP (imm, rs, rd, .SLLI) => execute_SHIFTIOP imm rs rd .SLLI
  | .MUL (rs2, rs1, rd, op) => execute_MUL rs2 rs1 rd op
  | .JALR (imm, rs, rd) => execute_JALR imm rs rd
  | _ => pure (.Illegal_Instruction ())

def halfword (offset : Nat) : BitVec 16 := bytes[offset + 1]!.toBitVec ++ bytes[offset]!.toBitVec

def highHalf (mapping : LinuxMapping) (base : Address) (offset : Nat) : BitVec 16 :=
  if offset + 4 ≤ bytes.length then halfword (offset + 2)
  else mappedBytes mapping (relativeAddress base (offset + 2)) 2

end Quic.CCAcked.RISCV64
