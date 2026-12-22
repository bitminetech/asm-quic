import Reference.QuicDeriveKeys

namespace Quic.InitialDerive

/-- QUIC v1 initial_salt. The input key material is the DCID without its length field. -/
def salt : List UInt8 :=
  [0x38,0x76,0x2c,0xf7,0xf5,0x59,0x34,0xb3,0x4d,0x17,
   0x9a,0xe6,0xa4,0xc8,0x0c,0xad,0xcc,0xbb,0x7f,0x0a]

inductive Side where
  | client
  | server
  deriving DecidableEq, Repr

def Side.label : Side → List UInt8
  | .client => [0x63,0x6c,0x69,0x65,0x6e,0x74,0x20,0x69,0x6e]
  | .server => [0x73,0x65,0x72,0x76,0x65,0x72,0x20,0x69,0x6e]

def literals := salt ++ Side.client.label ++ Side.server.label ++ Quic.DeriveKeys.labels

def block (data : List UInt8) : Crypto.Reference.ByteList := ⟨48,24,data.toByteArray⟩

def initial (dcid : List UInt8) : List UInt8 :=
  (CryptoEth.Cryptography.Hash.Hkdf.extract (block salt).bytes (block dcid).bytes).data.toList

def request (dcid : List UInt8) (side : Side) : Quic.ExpandLabel.Input :=
  ⟨initial dcid,side.label,[],32⟩

def secret (dcid : List UInt8) (side : Side) := Quic.ExpandLabel.reference (request dcid side)

def keys (dcid : List UInt8) (side : Side) := Quic.DeriveKeys.reference (secret dcid side)

def reference (dcid : List UInt8) : List UInt8 := keys dcid .client ++ keys dcid .server

end Quic.InitialDerive
