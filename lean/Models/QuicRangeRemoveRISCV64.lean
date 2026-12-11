import Models.RISCV64LinuxRAM

noncomputable section
namespace Quic.RangeRemove.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def imageBytes : List (BitVec 8) :=
  [0x30, 0x65, 0x8c, 0x61, 0xb1, 0x46, 0x63, 0xeb,
   0xc6, 0x02, 0x63, 0xf9, 0xc5, 0x02, 0x93, 0x06,
   0x05, 0x05, 0x13, 0x87, 0x15, 0x00, 0x63, 0x7f,
   0xc7, 0x00, 0x93, 0x17, 0x47, 0x00, 0xb6, 0x97,
   0x03, 0xb8, 0x07, 0x00, 0x83, 0xb8, 0x87, 0x00,
   0x23, 0xb8, 0x07, 0xff, 0x23, 0xbc, 0x17, 0xff,
   0xba, 0x85, 0xc5, 0xb7, 0x7d, 0x16, 0x30, 0xe5,
   0x01, 0x45, 0x82, 0x80, 0x09, 0x45, 0x82, 0x80]

def sites : List Nat := [0, 2, 4, 6, 10, 14, 18, 22, 26, 30, 32, 36, 40, 44, 48, 50, 52, 54, 56, 58, 60, 62]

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

end Quic.RangeRemove.RISCV64
