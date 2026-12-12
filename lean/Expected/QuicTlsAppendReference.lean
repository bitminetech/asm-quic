import Reference.QuicTlsAppend

namespace Quic.TlsAppend

open EthLib.Networking.Quic.Tls

def EthLibAgrees : Prop :=
  ∀ original encoded prior retried,
    validatedPrefix original encoded prior retried →
    original.append encoded = .ok ⟨appendBytes prior encoded, retried⟩

end Quic.TlsAppend

namespace Quic.TlsAppend

open EthLib.Networking.Quic.Tls

/-- The successful storage result has exactly the ETHLIB live transcript. -/
def StoredAgrees : Prop :=
  ∀ (original : Transcript) (encoded : ByteArray) retried used buffer,
    fits used encoded.size →
    used ≤ buffer.length →
    validatedPrefix original encoded (buffer.take used).toByteArray retried →
    let result := reference used encoded.size buffer encoded.data.toList
    original.append encoded = .ok ⟨(result.2.2.take result.2.1).toByteArray, retried⟩

end Quic.TlsAppend
