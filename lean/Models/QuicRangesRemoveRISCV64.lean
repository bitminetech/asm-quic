import Models.RISCV64LinuxRAM

noncomputable section
namespace Quic.RangesRemove.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def imageBytes : List (BitVec 8) :=
  [0x03, 0x47, 0x05, 0x00, 0x90, 0x61, 0x94, 0x65,
   0x63, 0xec, 0xe6, 0x02, 0x63, 0x7a, 0xe6, 0x02,
   0x93, 0x07, 0x85, 0x00, 0x13, 0x08, 0x16, 0x00,
   0x63, 0x7f, 0xe8, 0x00, 0x93, 0x18, 0x48, 0x00,
   0xbe, 0x98, 0x83, 0xb6, 0x08, 0x00, 0x23, 0xb8,
   0xd8, 0xfe, 0x83, 0xb6, 0x88, 0x00, 0x23, 0xbc,
   0xd8, 0xfe, 0x42, 0x86, 0xc5, 0xb7, 0x7d, 0x17,
   0x23, 0x00, 0xe5, 0x00, 0x01, 0x45, 0x82, 0x80,
   0x09, 0x45, 0x82, 0x80]

def sites : List Nat := [0, 4, 6, 8, 12, 16, 20, 24, 28, 32, 34, 38, 42, 46, 50, 52, 54, 56, 60, 62, 64, 66]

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
    | .C_ADD (dst, src) => execute_C_ADD dst src
    | .C_MV (dst, src) => execute_C_MV dst src
    | .C_JR src => execute_C_JR src
    | _ => .Illegal_Instruction ()
  match result with
  | .ExecuteAs expanded => expanded
  | _ => inst

end Quic.RangesRemove.RISCV64
