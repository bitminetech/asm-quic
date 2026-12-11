import Reference.QuicV2

namespace Quic.V2

/-- Public output fields appear together, after the pair has decoded. -/
abbrev Output := Nat × Nat × Nat

def result (wire : List UInt8) : Except UInt64 Output :=
  (reference wire).map fun (consumed, first, second, _) => (consumed, first, second)

/-- The aligned second call sees at most eight bytes of the first call's suffix. -/
def staged (wire : List UInt8) : Except UInt64 Output := do
  let (firstWidth, firstValue, rest) ← Vget.reference wire
  let (secondWidth, secondValue, _) ← Vget.reference (rest.take 8)
  pure (firstWidth + secondWidth, firstValue, secondValue)

/-- The frame caller supplies at most sixteen aligned bytes of its cursor's extent. -/
def atFrameCursor (wire : List UInt8) : Except UInt64 Output :=
  staged (wire.take 16)

/-- The boundary publishes the new fields together on success. -/
def publish (decode : List UInt8 → Except UInt64 Output) (wire : List UInt8)
    (previous : Output) : UInt64 × Output :=
  match decode wire with
  | .error status => (status, previous)
  | .ok fields => (0, fields)

end Quic.V2
