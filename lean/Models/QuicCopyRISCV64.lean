import Models.RISCV64LinuxRAM

noncomputable section
namespace Quic.Copy.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def imageBytes : List (BitVec 8) :=
  [0x10, 0x62, 0xb3, 0x66, 0xb5, 0x00, 0x9d, 0x8a,
   0x91, 0xea, 0x21, 0x47, 0x63, 0x68, 0xe6, 0x00,
   0x9c, 0x61, 0x1c, 0xe1, 0x21, 0x05, 0xa1, 0x05,
   0x61, 0x16, 0xcd, 0xbf, 0x09, 0xca, 0x83, 0xc7,
   0x05, 0x00, 0x23, 0x00, 0xf5, 0x00, 0x05, 0x05,
   0x85, 0x05, 0x7d, 0x16, 0xc5, 0xbf, 0x01, 0x45,
   0x82, 0x80, 0x01, 0x00]

def sites : List Nat := [0, 2, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 30, 34, 38, 40, 42, 44, 46, 48]

def bodyLength := 50

def halfword (offset : Nat) : BitVec 16 :=
  imageBytes[offset + 1]! ++ imageBytes[offset]!

/-- The generated Sail expansions of the compressed forms reached in this leaf. -/
def expand (inst : instruction) : instruction :=
  let result := match inst with
    | .C_LD (imm, src, dst) => execute_C_LD imm src dst
    | .C_SD (imm, src, dst) => execute_C_SD imm src dst
    | .C_LI (imm, dst) => execute_C_LI imm dst
    | .C_ADDI (imm, dst) => execute_C_ADDI imm dst
    | .C_J offset => execute_C_J offset
    | .C_ANDI (imm, dst) => execute_C_ANDI imm dst
    | .C_BNEZ (off, src) => execute_C_BNEZ off src
    | .C_BEQZ (off, src) => execute_C_BEQZ off src
    | .C_JR src => execute_C_JR src
    | _ => .Illegal_Instruction ()
  match result with
  | .ExecuteAs expanded => expanded
  | _ => inst

end Quic.Copy.RISCV64
