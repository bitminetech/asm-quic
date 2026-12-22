import EthLib.Cryptography.Hash.Sha256

namespace Quic.Reseed

/-- The old DRBG key comes first. Each input occupies exactly 32 bytes. -/
def update (key entropy : List UInt8) : List UInt8 :=
  (EthLib.Cryptography.Hash.Sha256.hash32 (key ++ entropy).toByteArray).toList

end Quic.Reseed
