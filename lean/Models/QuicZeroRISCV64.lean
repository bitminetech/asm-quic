import Models.RISCV64LinuxRAM

noncomputable section
namespace Quic.Zero.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def imageBytes : List (BitVec 8) :=
  [0x8c, 0x61, 0xa1, 0x46, 0x63, 0xe7, 0xd5, 0x00,
   0x23, 0x30, 0x05, 0x00, 0x21, 0x05, 0xe1, 0x15,
   0xd5, 0xbf, 0x91, 0xc5, 0x23, 0x00, 0x05, 0x00,
   0x05, 0x05, 0xfd, 0x15, 0xdd, 0xbf, 0x01, 0x45,
   0x82, 0x80, 0x01, 0x00]

def sites : List Nat := [0, 2, 4, 8, 12, 14, 16, 18, 20, 24, 26, 28, 30, 32]

def bodyLength := 34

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

end Quic.Zero.RISCV64
