import Expected.QuicCopyRISCV64Word
import Expected.QuicCidPutContract

noncomputable section
namespace Quic.CidPut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def imageBytes : List (BitVec 8) :=
  [0x94, 0x61, 0x14, 0xe2, 0x23, 0x34, 0x06, 0x00,
   0x23, 0x38, 0x06, 0x00, 0x23, 0x3c, 0x06, 0x00,
   0x21, 0x06, 0x89, 0xca, 0x83, 0x47, 0x05, 0x00,
   0x23, 0x00, 0xf6, 0x00, 0x05, 0x05, 0x05, 0x06,
   0xfd, 0x16, 0xc5, 0xbf, 0x01, 0x45, 0x82, 0x80,
   0x13, 0x00]

def sites : List Nat := [0, 2, 4, 8, 12, 16, 18, 20, 24, 28, 30, 32, 34, 36, 38]

def bodyLength : Nat := 40

def halfword (offset : Nat) : BitVec 16 :=
  imageBytes[offset + 1]! ++ imageBytes[offset]!


private abbrev r : BitVec 5 → regidx := .Regidx

def expandedAt : Nat → Option (Nat × instruction)
  | 0 => some (2, .LOAD (0, r 11, r 13, false, 8))
  | 2 => some (2, .STORE (0, r 13, r 12, 8))
  | 4 => some (4, .STORE (8, r 0, r 12, 8))
  | 8 => some (4, .STORE (16, r 0, r 12, 8))
  | 12 => some (4, .STORE (24, r 0, r 12, 8))
  | 16 => some (2, .ITYPE (8, r 12, r 12, .ADDI))
  | 18 => some (2, .BTYPE (18, r 0, r 13, .BEQ))
  | 20 => some (4, .LOAD (0, r 10, r 15, true, 1))
  | 24 => some (4, .STORE (0, r 15, r 12, 1))
  | 28 => some (2, .ITYPE (1, r 10, r 10, .ADDI))
  | 30 => some (2, .ITYPE (1, r 12, r 12, .ADDI))
  | 32 => some (2, .ITYPE (-1, r 13, r 13, .ADDI))
  | 34 => some (2, .JAL (-16, r 0))
  | 36 => some (2, .ITYPE (0, r 0, r 10, .ADDI))
  | 38 => some (2, .JALR (0, r 1, r 0))
  | _ => none

def decodeAt (offset : Nat) : SailM (Nat × instruction) := do
  let low := halfword offset
  if isRVC low then
    return (2, Quic.Copy.RISCV64.expand (← encdec_compressed_backwards low))
  else
    return (4, Quic.Copy.RISCV64.expand (← encdec_backwards (halfword (offset + 2) ++ low)))

def fetchWidth (offset : Nat) : Nat :=
  if offset % 4 = 0 ∨ isRVC (halfword offset) = false then 4 else 2

end Quic.CidPut.RISCV64
