import Reference.QuicDerIntGet
import EthLib.Serialization.Der

namespace Quic.DerSigGet

structure Outcome where
  found : Bool
  r : Option (List UInt8)
  s : Option (List UInt8)
  deriving Repr, DecidableEq

/-- Only canonical short-form SEQUENCEs that span the complete input can
reach the INTEGER readers. Results retain any successfully read scalars
when a later check rejects the signature. -/
def read (bytes : List UInt8) : Outcome :=
  let rejected : Outcome := ⟨false, none, none⟩
  match bytes with
  | tag :: length :: contents =>
    if tag = 48 ∧ 8 ≤ bytes.length ∧ bytes.length ≤ 72 ∧ length.toNat = contents.length then
      match Quic.DerIntGet.parse contents with
      | none => rejected
      | some (used, r) =>
        let remainder := contents.drop used
        match Quic.DerIntGet.parse remainder with
        | none => ⟨false, some r, none⟩
        | some (used', s) => ⟨used' == remainder.length, some r, some s⟩
    else rejected
  | _ => rejected

/-- The extent table gives the logical input length, outcome capacity and
signature capacity. A sizing failure publishes neither output. -/
def reference (input : List UInt8) (count foundCapacity signatureCapacity : Nat) :
    Nat × Option Outcome :=
  if foundCapacity < 8 ∨ signatureCapacity < 64 then (1, none)
  else (0, some (read (input.take count)))

def ethlibDecode (bytes : List UInt8) : Option (Nat × Nat) :=
  EthLib.Serialization.Der.decodeEcdsaScalars ⟨bytes.toArray⟩

end Quic.DerSigGet
