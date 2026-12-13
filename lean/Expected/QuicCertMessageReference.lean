import Reference.QuicCertMessage

namespace Quic.CertMessage

def u24 (n : Nat) : List UInt8 :=
  [0, UInt8.ofNat (n / 256), UInt8.ofNat n]

def header (n : Nat) : List UInt8 :=
  [11] ++ u24 (n + 9) ++ [0] ++ u24 (n + 5) ++ u24 n

def encoded (cert : List UInt8) : List UInt8 := header cert.length ++ cert ++ [0, 0]

def WireAgrees : Prop :=
  ∀ cert : List UInt8, 0 < cert.length → cert.length ≤ maxCertificate →
    reference cert = .ok (encoded cert)

end Quic.CertMessage
