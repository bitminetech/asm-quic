import Reference.QuicAlpnLibp2p

namespace Quic.AlpnLibp2p

def uint16 (hi lo : UInt8) : Nat := hi.toNat * 256 + lo.toNat

/-- None records a malformed vector, including a malformed suffix after a match. -/
def scan : Nat → List UInt8 → Option Bool
  | _, [] => some false
  | 0, _ :: _ => none
  | fuel + 1, size :: rest =>
    if 1 ≤ size.toNat ∧ size.toNat ≤ rest.length then
      (scan fuel (rest.drop size.toNat)).map fun found =>
        (rest.take size.toNat == protocol) || found
    else none

def wireOffers : List UInt8 → Bool
  | hi :: lo :: rest =>
    if rest.length ≤ 65533 ∧ 2 ≤ rest.length ∧ uint16 hi lo = rest.length then
      (scan rest.length rest).getD false
    else false
  | _ => false

end Quic.AlpnLibp2p
