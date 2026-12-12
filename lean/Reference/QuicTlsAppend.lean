import EthLib.Networking.Quic.Tls.Transcript

namespace Quic.TlsAppend

open EthLib.Networking.Quic.Tls

/-- Fixed byte capacity after the little-endian transcript count. -/
def capacity : Nat := 7440

/-- Whether both the existing prefix and the new message fit. -/
def fits (used count : Nat) : Prop := used ≤ capacity ∧ count ≤ capacity - used

instance (used count : Nat) : Decidable (fits used count) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Add a caller-validated message to the live transcript bytes. For a
HelloRetryRequest the caller first installs the synthetic message_hash. -/
def appendBytes (prefix encoded : ByteArray) : ByteArray := prefix ++ encoded

/-- Status, count, and complete capacity bytes. Failed calls preserve state. -/
def reference (used count : Nat) (buffer encoded : List UInt8) : Nat × Nat × List UInt8 :=
  if fits used count then
    (0, used + count, buffer.take used ++ encoded ++ buffer.drop (used + count))
  else
    (1, used, buffer)

/-- Relate the helper's entry prefix to ETHLIB's original transcript.
The retry branch requires the original ClientHello and a successful retry
check. Its effective prefix is the replacement already installed by the
caller, and its effective retry flag is true. -/
def validatedPrefix (original : Transcript) (encoded prefix : ByteArray)
    (retried : Bool) : Prop :=
  ∃ message, Wire.exact (decodeList 32) encoded.data.toList = .ok message ∧
    if message.isRetry then
      original.retried = false ∧ singleClientHello original.bytes = true ∧
      prefix = messageHash original.bytes ∧ retried = true
    else
      prefix = original.bytes ∧ retried = original.retried

end Quic.TlsAppend
