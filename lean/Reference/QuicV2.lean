import Reference.QuicVget

namespace Quic.V2

/-- Compose two ETHLIB decodes through their unconsumed suffix. -/
def reference (wire : List UInt8) : Except UInt64 (Nat × Nat × Nat × List UInt8) := do
  let (firstWidth, firstValue, rest) ← Vget.reference wire
  let (secondWidth, secondValue, suffix) ← Vget.reference rest
  pure (firstWidth + secondWidth, firstValue, secondValue, suffix)

end Quic.V2
