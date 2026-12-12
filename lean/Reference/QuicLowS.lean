import EthLib.Cryptography.Secp256k1.Sign

namespace Quic.LowS

open EthLib.Base.ByteOrder
open EthLib.Cryptography.Secp256k1 (Fn)
open EthLib.Cryptography.Secp256k1.Ecdsa (isLowS)

/-- Apply the pinned ETHLIB signing normalization to a nonzero scalar.
The range check precedes construction of a scalar-field element. -/
def normalize (s : Nat) : Option Fn :=
  if valid : 0 < s ∧ s < Fn.modulus then
    let scalar : Fn := ⟨s, valid.2⟩
    some (if isLowS scalar.val then scalar else -scalar)
  else none

/-- The network signature carries a fixed-width big-endian encoding. -/
def reference (input : Vector UInt8 32) : BitVec 64 × Vector UInt8 32 :=
  match normalize (ofBE input.toList) with
  | none => (2, input)
  | some scalar => (0, toBE 32 scalar.val)

end Quic.LowS
