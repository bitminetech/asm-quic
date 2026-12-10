import Proofs.Baseline
import Reference.QuicRd24

namespace Quic.Rd24

abbrev Word := BitVec 64

def AlignedExtent (base : Word) (size : Nat) : Prop :=
  base.toNat % 8 = 0 ∧ (Quic.Baseline.Region.mk base size).Valid

def Apart (a : Word) (an : Nat) (b : Word) (bn : Nat) : Prop :=
  ∀ i, i < an → ∀ j, j < bn → a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j

abbrev TraceEvent := Word × Option (Word × Nat) × Option (Word × Nat)

def relativeAddress (base : Word) (offset : Nat) : Word :=
  base + BitVec.ofNat 64 offset

/-- The wire read is allowed only when the independently supplied extent fits. -/
abbrev sufficient (available : Word) : Prop := 3 ≤ available.toNat

def decodeField (available : Word) (readByte : Word → BitVec 8) (input : Word) : Option Nat :=
  reference available.toNat (UInt8.ofBitVec (readByte input))
    (UInt8.ofBitVec (readByte (input + 1))) (UInt8.ofBitVec (readByte (input + 2)))

def writeReference (available : Word) (readByte : Word → BitVec 8) (input : Word)
    (unchanged : α) (store : Word → α) : α :=
  match decodeField available readByte input with
  | none => unchanged
  | some value => store (BitVec.ofNat 64 value)

def statusWord (available : Word) : Word :=
  BitVec.ofNat 64 (status (reference available.toNat 0 0 0))

end Quic.Rd24
