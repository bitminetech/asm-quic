import Reference.QuicSigalgsOk

namespace Quic.SigalgsOk

def uint16 (hi lo : UInt8) : Nat := hi.toNat * 256 + lo.toNat

def containsP256 : List UInt8 → Bool
  | hi :: lo :: rest => (hi == 4 && lo == 3) || containsP256 rest
  | _ => false

def wireOffers : List UInt8 → Bool
  | hi :: lo :: rest =>
    decide (rest.length + 2 ≤ 65535 ∧ 2 ≤ rest.length ∧
      rest.length % 2 = 0 ∧ uint16 hi lo = rest.length) && containsP256 rest
  | _ => false

end Quic.SigalgsOk
