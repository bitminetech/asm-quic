import Reference.QuicTlsAppend

namespace Quic.AppendIn

/-- A validated incoming handshake message borrows its four-byte header
immediately before the body. The extent is measured from the header. -/
def headerSize : Nat := 4

def encoded (header body : List UInt8) : List UInt8 := header ++ body

def reference (used : Nat) (buffer header body : List UInt8) :
    Nat × Nat × List UInt8 :=
  let message := encoded header body
  TlsAppend.reference used message.length buffer message

open EthLib.Networking.Quic.Tls

/-- Prior parsing and HelloRetryRequest staging are obligations of the
incoming handshake dispatcher. The wire header's bytes stay in the transcript. -/
def EthLibAgrees : Prop :=
  ∀ (original : Transcript) (header body : List UInt8) retried used buffer,
    header.length = headerSize →
    TlsAppend.fits used (encoded header body).length →
    used ≤ buffer.length →
    TlsAppend.validatedPrefix original (encoded header body).toByteArray
      (buffer.take used).toByteArray retried →
    let out := reference used buffer header body
    original.append (encoded header body).toByteArray =
      .ok ⟨(out.2.2.take out.2.1).toByteArray, retried⟩

end Quic.AppendIn
