import EthLib.Cryptography.Hash.Sha256

namespace Quic.PeerIDOk

/-- libp2p identity multihash for a short serialized key, SHA-256 otherwise. -/
def peerID (host : List UInt8) : List UInt8 :=
  if host.length ≤ 42 then 0 :: UInt8.ofNat host.length :: host
  else 0x12 :: 0x20 :: (EthLib.Cryptography.Hash.Sha256.hash32 host.toByteArray).toList

def reference (host expected : List UInt8) : BitVec 64 :=
  if peerID host = expected then 1 else 0

end Quic.PeerIDOk
