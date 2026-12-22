import EthLib.Cryptography.Hash.Sha256

namespace Quic.MessageHash

/-- RFC 8446 §4.4.1 replaces ClientHello1 by a synthetic handshake message.
Its three-byte length field is in network byte order. -/
def header : List UInt8 := [254,0,0,32]

def hashed (transcript : ByteArray) : List UInt8 :=
  (EthLib.Cryptography.Hash.Sha256.hash32 transcript).toList

def replace (transcript : ByteArray) : List UInt8 := header ++ hashed transcript

def lengthWord : List UInt8 := [36,0,0,0,0,0,0,0]

end Quic.MessageHash
