import Reference.AsmCrypto.HKDFSHA256

namespace Quic.HkdfExtract

abbrev Argument := Option (List UInt8)

def bytes (x : Argument) : List UInt8 := x.getD (List.replicate 32 0)

def valid (x : Argument) : Prop := (bytes x).length = 32

def block (x : Argument) : Crypto.Reference.ByteList :=
  ⟨56,24,⟨(bytes x).toArray⟩⟩

/-- The two absent arguments are independent. Each denotes 32 zero octets. -/
def reference (salt ikm : Argument) : List UInt8 :=
  (CryptoEth.Cryptography.Hash.Hkdf.extract (block salt).bytes (block ikm).bytes).data.toList

end Quic.HkdfExtract
