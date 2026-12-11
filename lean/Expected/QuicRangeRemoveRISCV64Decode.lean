import Models.QuicRangeRemoveRISCV64

noncomputable section
namespace Quic.RangeRemove.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

private abbrev r : BitVec 5 → regidx := .Regidx

def expandedAt : Nat → Option (Nat × instruction)
  | 0 => some (2, .LOAD (72, r 10, r 12, false, 8))
  | 2 => some (2, .LOAD (0, r 11, r 11, false, 8))
  | 4 => some (2, .ITYPE (12, r 0, r 13, .ADDI))
  | 6 => some (4, .BTYPE (54, r 12, r 13, .BLTU))
  | 10 => some (4, .BTYPE (50, r 12, r 11, .BGEU))
  | 14 => some (4, .ITYPE (80, r 10, r 13, .ADDI))
  | 18 => some (4, .ITYPE (1, r 11, r 14, .ADDI))
  | 22 => some (4, .BTYPE (30, r 12, r 14, .BGEU))
  | 26 => some (4, .SHIFTIOP (4, r 14, r 15, .SLLI))
  | 30 => some (2, .RTYPE (r 13, r 15, r 15, .ADD))
  | 32 => some (4, .LOAD (0, r 15, r 16, false, 8))
  | 36 => some (4, .LOAD (8, r 15, r 17, false, 8))
  | 40 => some (4, .STORE (-16, r 16, r 15, 8))
  | 44 => some (4, .STORE (-8, r 17, r 15, 8))
  | 48 => some (2, .RTYPE (r 14, r 0, r 11, .ADD))
  | 50 => some (2, .JAL (-32, r 0))
  | 52 => some (2, .ITYPE (-1, r 12, r 12, .ADDI))
  | 54 => some (2, .STORE (72, r 12, r 10, 8))
  | 56 => some (2, .ITYPE (0, r 0, r 10, .ADDI))
  | 58 => some (2, .JALR (0, r 1, r 0))
  | 60 => some (2, .ITYPE (2, r 0, r 10, .ADDI))
  | 62 => some (2, .JALR (0, r 1, r 0))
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

end Quic.RangeRemove.RISCV64
