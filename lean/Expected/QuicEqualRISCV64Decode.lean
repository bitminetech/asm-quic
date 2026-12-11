import Models.QuicEqualRISCV64

noncomputable section
namespace Quic.Equal.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

private abbrev r : BitVec 5 → regidx := .Regidx

def expandedAt : Nat → Option (Nat × instruction)
  | 0 => some (2, .LOAD (0, r 12, r 12, false, 8))
  | 2 => some (2, .ITYPE (0, r 0, r 14, .ADDI))
  | 4 => some (2, .BTYPE (24, r 0, r 12, .BEQ))
  | 6 => some (4, .LOAD (0, r 10, r 15, true, 1))
  | 10 => some (4, .LOAD (0, r 11, r 16, true, 1))
  | 14 => some (4, .RTYPE (r 16, r 15, r 15, .XOR))
  | 18 => some (2, .RTYPE (r 15, r 14, r 14, .OR))
  | 20 => some (2, .ITYPE (1, r 10, r 10, .ADDI))
  | 22 => some (2, .ITYPE (1, r 11, r 11, .ADDI))
  | 24 => some (2, .ITYPE (-1, r 12, r 12, .ADDI))
  | 26 => some (2, .JAL (-22, r 0))
  | 28 => some (4, .ITYPE (1, r 14, r 14, .SLTIU))
  | 32 => some (2, .STORE (0, r 14, r 13, 8))
  | 34 => some (2, .ITYPE (0, r 0, r 10, .ADDI))
  | 36 => some (2, .ITYPE (0, r 0, r 14, .ADDI))
  | 38 => some (2, .ITYPE (0, r 0, r 15, .ADDI))
  | 40 => some (2, .ITYPE (0, r 0, r 16, .ADDI))
  | 42 => some (2, .JALR (0, r 1, r 0))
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

end Quic.Equal.RISCV64
