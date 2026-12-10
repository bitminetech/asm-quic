import EthLib.Base.ByteOrder

namespace Quic.Rd16

/-- The accessible extent controls whether the parser produces a value. -/
def reference (available : Nat) (first second : UInt8) : Option Nat :=
  if 2 ≤ available then some (EthLib.Base.ByteOrder.ofBE [first, second]) else none

/-- A truncated wire field has no decoded output. -/
def status : Option Nat → Nat
  | some _ => 0
  | none => 2

end Quic.Rd16
