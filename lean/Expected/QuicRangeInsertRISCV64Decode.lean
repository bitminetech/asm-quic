import Models.QuicRangeInsertRISCV64

noncomputable section
namespace Quic.RangeInsert.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

private abbrev r : BitVec 5 → regidx := .Regidx

def expandedAt : Nat → Option (Nat × instruction)
  | 0 => some (2, .LOAD (72, r 10, r 13, false, 8))
  | 2 => some (2, .LOAD (0, r 11, r 11, false, 8))
  | 4 => some (2, .ITYPE (12, r 0, r 14, .ADDI))
  | 6 => some (4, .BTYPE (78, r 13, r 14, .BLTU))
  | 10 => some (4, .BTYPE (74, r 11, r 13, .BLTU))
  | 14 => some (4, .BTYPE (66, r 14, r 11, .BEQ))
  | 18 => some (4, .BTYPE (6, r 14, r 13, .BLTU))
  | 22 => some (2, .ITYPE (-1, r 13, r 13, .ADDI))
  | 24 => some (2, .LOAD (0, r 12, r 12, false, 8))
  | 26 => some (4, .ITYPE (80, r 10, r 14, .ADDI))
  | 30 => some (2, .RTYPE (r 13, r 0, r 15, .ADD))
  | 32 => some (4, .BTYPE (30, r 15, r 11, .BGEU))
  | 36 => some (4, .SHIFTIOP (4, r 15, r 16, .SLLI))
  | 40 => some (2, .RTYPE (r 14, r 16, r 16, .ADD))
  | 42 => some (4, .LOAD (-16, r 16, r 17, false, 8))
  | 46 => some (4, .LOAD (-8, r 16, r 5, false, 8))
  | 50 => some (4, .STORE (0, r 17, r 16, 8))
  | 54 => some (4, .STORE (8, r 5, r 16, 8))
  | 58 => some (2, .ITYPE (-1, r 15, r 15, .ADDI))
  | 60 => some (2, .JAL (-28, r 0))
  | 62 => some (4, .SHIFTIOP (4, r 11, r 16, .SLLI))
  | 66 => some (2, .RTYPE (r 14, r 16, r 16, .ADD))
  | 68 => some (4, .STORE (0, r 12, r 16, 8))
  | 72 => some (4, .STORE (8, r 12, r 16, 8))
  | 76 => some (2, .ITYPE (1, r 13, r 13, .ADDI))
  | 78 => some (2, .STORE (72, r 13, r 10, 8))
  | 80 => some (2, .ITYPE (0, r 0, r 10, .ADDI))
  | 82 => some (2, .JALR (0, r 1, r 0))
  | 84 => some (2, .ITYPE (2, r 0, r 10, .ADDI))
  | 86 => some (2, .JALR (0, r 1, r 0))
  | _ => none

def decodeAt (offset : Nat) : SailM (Nat × instruction) := do
  let low := halfword offset
  if isRVC low then
    return (2, expand (← encdec_compressed_backwards low))
  else
    return (4, expand (← encdec_backwards (halfword (offset + 2) ++ low)))

def ImagePartitionExpected : Prop :=
  ((sites.map fun i => (expandedAt i).get!.1).scanl Nat.add 0) = sites ++ [imageBytes.length]

def DecodeExpected : Prop :=
  ∀ (m : RAMMachine) (offset : Nat), offset ∈ sites →
    (currentlyEnabled .Ext_Zca).run m = .ok true m →
    (currentlyEnabled .Ext_Zicfilp).run m = .ok false m →
    (decodeAt offset).run m = .ok (expandedAt offset).get! m

/-- Aligned targets fetch a word. A compressed instruction at offset 2
within a word needs only its own halfword. The linked entry is word-aligned. -/
def FetchExtentExpected : Prop :=
  ∀ offset ∈ sites,
    let width := if offset % 4 = 0 ∨ isRVC (halfword offset) = false then 4 else 2
    offset % 2 = 0 ∧ offset + width ≤ imageBytes.length

end Quic.RangeInsert.RISCV64
