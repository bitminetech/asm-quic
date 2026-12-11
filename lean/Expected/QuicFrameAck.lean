import Reference.QuicFrameAck

namespace Quic.FrameAck.Expected

def wireBase : Nat := 224
def wireSize : Nat := 1776
def scratchBase : Nat := 2000
def scratchSize : Nat := 14336 - scratchBase
def rangeBase : Nat := 128
def capacity : Nat := (scratchSize - rangeBase) / 16

/-- The caller splits the opened packet input from the writable workspace.
The 48-byte frame temporary area begins at workspace offset 64. -/
abbrev CallerPartition : Prop :=
  ∀ (first last : Nat), first ≤ last → last ≤ wireSize →
    wireBase + first ≤ wireBase + last ∧ wireBase + last ≤ scratchBase ∧
    wireBase % 8 = 0 ∧ scratchBase % 16 = 0 ∧
    8 ≤ 64 ∧ 64 + 48 ≤ rangeBase ∧ scratchBase + scratchSize = 14336

/-- Each additional decoded range consumes two nonempty varints. -/
abbrev PlaintextCapacity : Prop :=
  ∀ (additional bytes : Nat), additional * 2 ≤ bytes → bytes ≤ 1520 - 16 →
    additional + 1 ≤ capacity

/-- A checked index permits two full, aligned 64-bit stores. -/
abbrev StoreBounds : Prop :=
  ∀ (index : Nat), index < capacity →
    rangeBase + index * 16 < rangeBase + index * 16 + 8 ∧
    rangeBase + index * 16 + 16 ≤ scratchSize ∧
    (rangeBase + index * 16) % 8 = 0

/-- The two guarded subtractions implement the bound of RFC 9000 §19.3.1. -/
abbrev RangeBounds : Prop :=
  ∀ (prior gap length : Nat),
    (gap + 2 ≤ prior ∧ length ≤ prior - (gap + 2)) ↔
      gap + 2 + length ≤ prior

abbrev Descending : Prop :=
  ∀ (prior gap length : Nat), gap + 2 + length ≤ prior →
    prior - (gap + 2) - length ≤ prior - (gap + 2) ∧
    prior - (gap + 2) + 2 ≤ prior

/-- Saturating the decoded delay preserves the confirmed cap and pre-confirmation
RTT adjustment, which consumes a strictly finite latest-minus-minimum delta. -/
abbrev ConfirmedDelay : Prop :=
  ∀ (encoded exp cap : Nat), cap ≤ wordMax →
    min (delayMicros encoded exp) cap = min (encoded * 2^exp) cap

abbrev UnconfirmedDelay : Prop :=
  ∀ (encoded exp latest minimum : Nat), latest < wordMax →
    (if delayMicros encoded exp ≤ latest - minimum
       then latest - delayMicros encoded exp else latest) =
    (if encoded * 2^exp ≤ latest - minimum
       then latest - encoded * 2^exp else latest)

/-- All valid exponents fit the register-shift count. A word shift loses no
bits exactly when its round trip recovers the original unsigned word. -/
abbrev SaturatingShift : Prop :=
  ∀ (encoded : BitVec 64) (exp : Nat), exp ≤ 20 →
    (let shifted := encoded <<< exp
     if shifted >>> exp = encoded then shifted.toNat else wordMax) =
      delayMicros encoded.toNat exp

end Quic.FrameAck.Expected
