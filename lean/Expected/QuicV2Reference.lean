import Requirements.QuicV2

namespace Quic.V2

def StagedExpected : Prop :=
  ∀ wire : List UInt8, staged wire = result wire

def FrameExpected : Prop :=
  ∀ wire : List UInt8, atFrameCursor wire = result wire

def RollbackExpected : Prop :=
  ∀ (wire : List UInt8) (previous : Output) (status : UInt64),
    result wire = .error status → publish staged wire previous = (status, previous)

def WidthExpected : Prop :=
  ∀ (wire : List UInt8) (used first second : Nat),
    result wire = .ok (used, first, second) → 2 ≤ used ∧ used ≤ 16 ∧ used ≤ wire.length

end Quic.V2
