import Models.AsmCrypto.HKDFSHA256Image

namespace Quic.HkdfExtract

abbrev Addr := BitVec 64

def atByte (base : Addr) (i : Nat) := base + BitVec.ofNat 64 i

def within (base : Addr) (n : Nat) (p : Addr) : Prop :=
  base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + n

/-- Stack subregions are addressed from the lowest byte of the private
allocation. The extent includes space for the deepest nested SHA call. -/
structure Stack (low : Addr) (size : Nat) : Prop where
  fits : low.toNat + size ≤ 2^64
  aligned : low.toNat % 16 = 0

end Quic.HkdfExtract
