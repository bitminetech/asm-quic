import Models.QuicZeroRISCV64

noncomputable section
namespace Quic.Zero.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

private abbrev r : BitVec 5 → regidx := .Regidx

def expandedAt : Nat → Option (Nat × instruction)
  | 0 => some (2, .LOAD (0, r 11, r 11, false, 8))
  | 2 => some (2, .ITYPE (8, r 0, r 13, .ADDI))
  | 4 => some (4, .BTYPE (14, r 13, r 11, .BLTU))
  | 8 => some (4, .STORE (0, r 0, r 10, 8))
  | 12 => some (2, .ITYPE (8, r 10, r 10, .ADDI))
  | 14 => some (2, .ITYPE (-8, r 11, r 11, .ADDI))
  | 16 => some (2, .JAL (-12, r 0))
  | 18 => some (2, .BTYPE (12, r 0, r 11, .BEQ))
  | 20 => some (4, .STORE (0, r 0, r 10, 1))
  | 24 => some (2, .ITYPE (1, r 10, r 10, .ADDI))
  | 26 => some (2, .ITYPE (-1, r 11, r 11, .ADDI))
  | 28 => some (2, .JAL (-10, r 0))
  | 30 => some (2, .ITYPE (0, r 0, r 10, .ADDI))
  | 32 => some (2, .JALR (0, r 1, r 0))
  | _ => none

def decodeAt (offset : Nat) : SailM (Nat × instruction) := do
  let low := halfword offset
  if isRVC low then
    return (2, expand (← encdec_compressed_backwards low))
  else
    return (4, expand (← encdec_backwards (halfword (offset + 2) ++ low)))

def ImagePartitionExpected : Prop :=
  ((sites.map fun i => (expandedAt i).get!.1).scanl Nat.add 0) = sites ++ [bodyLength]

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

end Quic.Zero.RISCV64
