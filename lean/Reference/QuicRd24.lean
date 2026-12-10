import Reference.QuicGet24

namespace Quic.Rd24

/-- The accessible extent controls whether the parser produces a value. -/
def reference (available : Nat) (b0 b1 b2 : UInt8) : Option Nat :=
  if 3 ≤ available then some (Quic.Get24.reference b0 b1 b2) else none

/-- A truncated wire field has no decoded output. -/
def status : Option Nat → Nat
  | some _ => 0
  | none => 2

end Quic.Rd24
