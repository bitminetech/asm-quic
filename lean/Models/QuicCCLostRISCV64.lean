import Models.RISCV64WordRAM
import Requirements.QuicCCLost

noncomputable section
namespace Quic.CCLost.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def bytes : List UInt8 :=
  [0x93,0x07,0xf5,0x7f, 0x8c,0x61, 0x83,0xb6,0x97,0x0c, 0x63,0xf2,0xb6,0x02,
   0x10,0x62, 0xa3,0xb4,0xc7,0x0c, 0x83,0xb6,0x97,0x0b, 0x85,0x82,
   0xa3,0xb0,0xd7,0x0c, 0x05,0x67, 0x13,0x07,0x07,0x96, 0x63,0xf3,0xe6,0x00,
   0xba,0x86, 0xa3,0xbc,0xd7,0x0a, 0x01,0x45, 0x82,0x80]

def offsets : List Nat := [0,4,6,10,14,16,20,24,26,30,32,36,40,42,46,48]

private abbrev r : BitVec 5 → regidx := .Regidx

/-- The standard compressed expansions supply the corresponding pinned base
    handlers. The pinned compressed handlers at these sites are placeholders. -/
def executeSite : instruction → SailM ExecutionResult
  | .ITYPE (imm, rs, rd, .ADDI) => execute_ITYPE imm rs rd .ADDI
  | .LOAD (imm, rs, rd, false, 8) => execute_LOAD imm rs rd false 8
  | .STORE (imm, rs, rd, 8) => execute_STORE imm rs rd 8
  | .BTYPE (imm, rs, rd, .BGEU) => execute_BTYPE imm rs rd .BGEU
  | .C_LD (0, .Cregidx rs, .Cregidx rd) =>
      execute_LOAD 0 (r (rs.zeroExtend 5 + 8)) (r (rd.zeroExtend 5 + 8)) false 8
  | .C_SRLI (imm, .Cregidx rs) =>
      execute_SHIFTIOP imm (r (rs.zeroExtend 5 + 8)) (r (rs.zeroExtend 5 + 8)) .SRLI
  | .C_LUI (imm, rd) => execute_UTYPE (imm.signExtend 20) rd .LUI
  | .C_MV (rd, rs) => execute_RTYPE rs (r 0) rd .ADD
  | .C_LI (imm, rd) => execute_ITYPE (imm.signExtend 12) (r 0) rd .ADDI
  | .C_JR rs => execute_JALR 0 rs (r 0)
  | _ => pure (.Illegal_Instruction ())

def retireSteps : Nat → SailM Bool
  | 0 => pure true
  | n + 1 => do
      let ok ← retireFetched executeSite
      if ok then retireSteps n else pure false

def halfword (offset : Nat) : BitVec 16 := bytes[offset + 1]!.toBitVec ++ bytes[offset]!.toBitVec

def highHalf (mapping : LinuxMapping) (base : Address) (offset : Nat) : BitVec 16 :=
  if offset + 4 ≤ bytes.length then halfword (offset + 2)
  else mappedBytes mapping (relativeAddress base (offset + 2)) 2

end Quic.CCLost.RISCV64
