import Reference.QuicLowS

namespace Quic.LowS

open EthLib.Cryptography.Secp256k1 (Fn)

/-- Numeric behavior on the unsigned 256-bit interpretation of the input. -/
def required (s : Nat) : Option Nat :=
  if s = 0 ∨ Fn.modulus ≤ s then none
  else some (if s ≤ Fn.modulus / 2 then s else Fn.modulus - s)

/-- Malformed encodings leave the state untouched and return invalid argument. -/
def status (s : Nat) : BitVec 64 :=
  if (required s).isSome then 0 else 2

end Quic.LowS
