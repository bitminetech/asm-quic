import Reference.QuicDerDigits

namespace Quic.DerDigits

/-- The numerical requirement for a decimal field starting at a partial value. -/
def parse (n : Nat) : List UInt8 → Option Nat
  | [] => some n
  | byte :: rest =>
    if 48 ≤ byte.toNat ∧ byte.toNat ≤ 57 then
      parse (n * 10 + (byte.toNat - 48)) rest
    else none

def encode : Option Nat → BitVec 64
  | some n => BitVec.ofNat 64 n
  | none => -1

end Quic.DerDigits
