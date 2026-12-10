import EthLib.Base.ByteOrder

namespace Quic.Rd8

/-- The accessible extent controls whether the parser produces a value. -/
def reference (available : Nat) (byte : UInt8) : Option Nat :=
  if 1 ≤ available then some (EthLib.Base.ByteOrder.ofBE [byte]) else none

/-- A truncated wire field has no decoded output. -/
def status : Option Nat → Nat
  | some _ => 0
  | none => 2

end Quic.Rd8
