import Models.RISCV64WordRAM
import Requirements.QuicRd24

noncomputable section
namespace Quic.Rd24.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def bytes : List UInt8 :=
  [0x94, 0x61, 0x0d, 0x47, 0x63, 0xef, 0xe6, 0x00,
   0x83, 0x46, 0x05, 0x00, 0x03, 0x47, 0x15, 0x00, 0x83, 0x47, 0x25, 0x00,
   0xc2, 0x06, 0x22, 0x07, 0xd9, 0x8e, 0xdd, 0x8e, 0x14, 0xe2, 0x01, 0x45, 0x82, 0x80,
   0x09, 0x45, 0x82, 0x80]

def offsets : List Nat := [0, 2, 4, 8, 12, 16, 20, 22, 24, 26, 28, 30, 32, 34, 36]

private abbrev r : BitVec 5 → regidx := .Regidx

/-- Standard compressed expansions call the pinned Sail base handlers. -/
def executeSite : instruction → SailM ExecutionResult
  | .LOAD (imm, rs, rd, true, 1) => execute_LOAD imm rs rd true 1
  | .BTYPE (imm, rs, rd, .BLTU) => execute_BTYPE imm rs rd .BLTU
  | .C_LD (0, .Cregidx rs, .Cregidx rd) =>
      execute_LOAD 0 (r (rs.zeroExtend 5 + 8)) (r (rd.zeroExtend 5 + 8)) false 8
  | .C_SD (0, .Cregidx rd, .Cregidx rs) =>
      execute_STORE 0 (r (rs.zeroExtend 5 + 8)) (r (rd.zeroExtend 5 + 8)) 8
  | .C_SLLI (imm, rs) => execute_SHIFTIOP imm rs rs .SLLI
  | .C_OR (.Cregidx rd, .Cregidx rs) =>
      execute_RTYPE (r (rs.zeroExtend 5 + 8)) (r (rd.zeroExtend 5 + 8))
        (r (rd.zeroExtend 5 + 8)) .OR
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

end Quic.Rd24.RISCV64
