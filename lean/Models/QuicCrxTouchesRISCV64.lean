import Models.RISCV64LinuxRAM

noncomputable section
namespace Quic.CrxTouches.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

def image : List (BitVec 8) :=
  [0x14,0x61,0x98,0x61,0x9c,0x65,0x21,0x05,0x81,0x45,0x81,0xce,0x03,0x38,0x05,0x00,
   0x83,0x38,0x85,0x00,0x41,0x05,0xfd,0x16,0xe3,0xe9,0x07,0xff,0xe3,0xe7,0xe8,0xfe,
   0x85,0x45,0x0c,0xe2,0x01,0x45,0x82,0x80]

def sites : List Nat := [0,2,4,6,8,10,12,16,20,22,24,28,32,34,36,38]

def halfword (offset : Nat) : BitVec 16 := image[offset + 1]! ++ image[offset]!

def expand (inst : instruction) : instruction :=
  let result := match inst with
    | .C_LD (imm, src, dst) => execute_C_LD imm src dst
    | .C_SD (imm, src, dst) => execute_C_SD imm src dst
    | .C_LI (imm, dst) => execute_C_LI imm dst
    | .C_ADDI (imm, dst) => execute_C_ADDI imm dst
    | .C_BEQZ (imm, src) => execute_C_BEQZ imm src
    | .C_JR src => execute_C_JR src
    | _ => .Illegal_Instruction ()
  match result with
  | .ExecuteAs expanded => expanded
  | _ => inst

private abbrev r : BitVec 5 → regidx := .Regidx

def expandedAt : Nat → Option (Nat × instruction)
  | 0 => some (2, .LOAD (0, r 10, r 13, false, 8))
  | 2 => some (2, .LOAD (0, r 11, r 14, false, 8))
  | 4 => some (2, .LOAD (8, r 11, r 15, false, 8))
  | 6 => some (2, .ITYPE (8, r 10, r 10, .ADDI))
  | 8 => some (2, .ITYPE (0, r 0, r 11, .ADDI))
  | 10 => some (2, .BTYPE (24, r 0, r 13, .BEQ))
  | 12 => some (4, .LOAD (0, r 10, r 16, false, 8))
  | 16 => some (4, .LOAD (8, r 10, r 17, false, 8))
  | 20 => some (2, .ITYPE (16, r 10, r 10, .ADDI))
  | 22 => some (2, .ITYPE (-1, r 13, r 13, .ADDI))
  | 24 => some (4, .BTYPE (-14, r 16, r 15, .BLTU))
  | 28 => some (4, .BTYPE (-18, r 14, r 17, .BLTU))
  | 32 => some (2, .ITYPE (1, r 0, r 11, .ADDI))
  | 34 => some (2, .STORE (0, r 11, r 12, 8))
  | 36 => some (2, .ITYPE (0, r 0, r 10, .ADDI))
  | 38 => some (2, .JALR (0, r 1, r 0))
  | _ => none

def decodeAt (offset : Nat) : SailM (Nat × instruction) := do
  let low := halfword offset
  if isRVC low then
    return (2, expand (← encdec_compressed_backwards low))
  else
    return (4, expand (← encdec_backwards (halfword (offset + 2) ++ low)))

end Quic.CrxTouches.RISCV64
