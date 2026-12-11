import Models.RISCV64LinuxRAM

noncomputable section
namespace Quic.StreamRef.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def image : List (BitVec 8) :=
  [0x98, 0x7a, 0x93, 0x17, 0x47, 0x00, 0xb6, 0x97, 0x93, 0x87, 0x07, 0x04,
   0x03, 0x48, 0x05, 0x00, 0x83, 0xd8, 0x05, 0x00, 0x83, 0x62, 0x06, 0x00,
   0xc2, 0x08, 0x33, 0x68, 0x18, 0x01, 0x82, 0x12, 0x33, 0x68, 0x58, 0x00,
   0x23, 0xb0, 0x07, 0x01, 0x23, 0xb4, 0x07, 0x00, 0x05, 0x07, 0x98, 0xfa,
   0x01, 0x45, 0x82, 0x80]

def fetchImage : List (BitVec 8) := image ++ [0x13, 0x00]
def offsets : List Nat := [0, 2, 6, 8, 12, 16, 20, 24, 26, 30, 32, 36, 40, 44, 46, 48, 50]

def half (off : Nat) : BitVec 16 := fetchImage[off+1]! ++ fetchImage[off]!
def word (off : Nat) : BitVec 32 := half (off + 2) ++ half off

abbrev r : BitVec 5 → regidx := .Regidx

def expand (inst : instruction) : instruction :=
  let result := match inst with
    | .C_LD (imm, src, dst) => execute_C_LD imm src dst
    | .C_SD (imm, src, base) => execute_C_SD imm src base
    | .C_ADD (dst, src) => execute_C_ADD dst src
    | .C_ADDI (imm, dst) => execute_C_ADDI imm dst
    | .C_LI (imm, dst) => execute_C_LI imm dst
    | .C_SLLI (imm, dst) => execute_C_SLLI imm dst
    | .C_JR src => execute_C_JR src
    | _ => .Illegal_Instruction ()
  match result with
  | .ExecuteAs expanded => expanded
  | _ => inst

def executeSite (i : instruction) : SailM ExecutionResult :=
  match expand i with
  | .LOAD (imm, src, dst, unsigned, width) => execute_LOAD imm src dst unsigned width
  | .STORE (imm, src, base, width) => execute_STORE imm src base width
  | .SHIFTIOP (imm, src, dst, op) => execute_SHIFTIOP imm src dst op
  | .RTYPE (src, lhs, dst, op) => execute_RTYPE src lhs dst op
  | .ITYPE (imm, src, dst, op) => execute_ITYPE imm src dst op
  | .JALR (imm, src, dst) => execute_JALR imm src dst
  | _ => pure (.Illegal_Instruction ())

def retireSteps : Nat → SailM Bool
  | 0 => pure true
  | n+1 => do
      let retired ← retireFetched executeSite
      if retired then retireSteps n else pure false

end Quic.StreamRef.RISCV64
