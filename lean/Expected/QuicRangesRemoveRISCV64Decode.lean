import Models.QuicRangesRemoveRISCV64

noncomputable section
namespace Quic.RangesRemove.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

private abbrev r : BitVec 5 → regidx := .Regidx

def expandedAt : Nat → Option (Nat × instruction)
  | 0 => some (4, .LOAD (0, r 10, r 14, true, 1))
  | 4 => some (2, .LOAD (0, r 11, r 12, false, 8))
  | 6 => some (2, .LOAD (8, r 11, r 13, false, 8))
  | 8 => some (4, .BTYPE (56, r 14, r 13, .BLTU))
  | 12 => some (4, .BTYPE (52, r 14, r 12, .BGEU))
  | 16 => some (4, .ITYPE (8, r 10, r 15, .ADDI))
  | 20 => some (4, .ITYPE (1, r 12, r 16, .ADDI))
  | 24 => some (4, .BTYPE (30, r 14, r 16, .BGEU))
  | 28 => some (4, .SHIFTIOP (4, r 16, r 17, .SLLI))
  | 32 => some (2, .RTYPE (r 15, r 17, r 17, .ADD))
  | 34 => some (4, .LOAD (0, r 17, r 13, false, 8))
  | 38 => some (4, .STORE (-16, r 13, r 17, 8))
  | 42 => some (4, .LOAD (8, r 17, r 13, false, 8))
  | 46 => some (4, .STORE (-8, r 13, r 17, 8))
  | 50 => some (2, .RTYPE (r 16, r 0, r 12, .ADD))
  | 52 => some (2, .JAL (-32, r 0))
  | 54 => some (2, .ITYPE (-1, r 14, r 14, .ADDI))
  | 56 => some (4, .STORE (0, r 14, r 10, 1))
  | 60 => some (2, .ITYPE (0, r 0, r 10, .ADDI))
  | 62 => some (2, .JALR (0, r 1, r 0))
  | 64 => some (2, .ITYPE (2, r 0, r 10, .ADDI))
  | 66 => some (2, .JALR (0, r 1, r 0))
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

end Quic.RangesRemove.RISCV64
