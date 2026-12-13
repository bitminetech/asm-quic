import EthLib.Networking.Quic.Tls.Messages

namespace Quic.CertMessage

open EthLib.Networking.Quic.Tls

/-- Capacity of the locally generated certificate field. -/
def maxCertificate : Nat := 512

/-- The TLS 1.3 wire encoder for one X.509 certificate and no request context or extensions. -/
def reference (cert : List UInt8) : Except Wire.Error (List UInt8) :=
  encodeList 32 (.certificate ⟨ByteArray.empty, [⟨cert.toByteArray, []⟩]⟩)

def messageSize (count : Nat) : Nat := 13 + count

/-- Validate the requested copy against the independently accessible source and destination. -/
def status (count sourceExtent offset destinationExtent : Nat) : Nat :=
  if count = 0 ∨ maxCertificate < count ∨ sourceExtent < count ∨ destinationExtent < offset then
    2
  else if destinationExtent - offset < messageSize count then
    1
  else
    0

end Quic.CertMessage
