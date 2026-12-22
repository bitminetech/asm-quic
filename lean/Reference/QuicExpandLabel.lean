import Reference.AsmCrypto.HKDFSHA256

namespace Quic.ExpandLabel

structure Input where
  secret : List UInt8
  label : List UInt8
  context : List UInt8
  length : Nat

def Admitted (x : Input) :=
  x.secret.length = 32 ∧ x.label.length ≤ 32 ∧ x.context.length ≤ 32 ∧ x.length ≤ 64

/-- TLS 1.3 HkdfLabel with a two-byte big-endian output length. -/
def encode (x : Input) : List UInt8 :=
  [UInt8.ofNat (x.length / 256), UInt8.ofNat x.length, UInt8.ofNat (6 + x.label.length),
    0x74, 0x6c, 0x73, 0x31, 0x33, 0x20] ++ x.label ++ [UInt8.ofNat x.context.length] ++ x.context

def key (x : Input) : Crypto.Reference.ByteList := ⟨56,24,x.secret.toByteArray⟩
def info (x : Input) : Crypto.Reference.ByteList := ⟨104,24,(encode x).toByteArray⟩

def reference (x : Input) : List UInt8 :=
  (Crypto.Reference.hkdfExpandBytes (key x).bytes (info x).bytes x.length).data.toList

end Quic.ExpandLabel
