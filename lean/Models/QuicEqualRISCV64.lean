import Models.RISCV64LinuxRAM

noncomputable section
namespace Quic.Equal.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def imageBytes : List (BitVec 8) :=
  [0x10, 0x62, 0x01, 0x47, 0x01, 0xce, 0x83, 0x47,
   0x05, 0x00, 0x03, 0xc8, 0x05, 0x00, 0xb3, 0xc7,
   0x07, 0x01, 0x5d, 0x8f, 0x05, 0x05, 0x85, 0x05,
   0x7d, 0x16, 0xed, 0xb7, 0x13, 0x37, 0x17, 0x00,
   0x98, 0xe2, 0x01, 0x45, 0x01, 0x47, 0x81, 0x47,
   0x01, 0x48, 0x82, 0x80]

def sites : List Nat :=
  [0, 2, 4, 6, 10, 14, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42]

def bodyLength := 44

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
    | .C_OR (dst, src) => execute_C_OR dst src
    | .C_BEQZ (off, src) => execute_C_BEQZ off src
    | .C_JR src => execute_C_JR src
    | _ => .Illegal_Instruction ()
  match result with
  | .ExecuteAs expanded => expanded
  | _ => inst

end Quic.Equal.RISCV64
