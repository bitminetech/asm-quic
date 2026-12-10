import Proofs.Baseline
import Reference.QuicCCLost

namespace Quic.CCLost

abbrev Word := BitVec 64

def connectionSize : Nat := 0x9d8
def windowOffset : Word := 0x8b8
def thresholdOffset : Word := 0x8c0
def recoveryOffset : Word := 0x8c8

def AlignedExtent (base : Word) (size : Nat) : Prop :=
  base.toNat % 8 = 0 ∧ (Quic.Baseline.Region.mk base size).Valid

def Apart (a : Word) (an : Nat) (b : Word) (bn : Nat) : Prop :=
  ∀ i, i < an → ∀ j, j < bn → a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j

def snapshot (readWord : Word → Word) (conn : Word) : CongestionState :=
  ⟨readWord (conn + recoveryOffset), readWord (conn + windowOffset),
   readWord (conn + thresholdOffset)⟩

/-- Address/width events are attached to the instruction which issues them. -/
abbrev TraceEvent := Word × Option (Word × Nat) × Option (Word × Nat)

def relativeAddress (base : Word) (offset : Nat) : Word :=
  base + BitVec.ofNat 64 offset

end Quic.CCLost
