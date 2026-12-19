import EthLib.Networking.Quic.Tls.Placement
import EthLib.Networking.Quic.Tls.Extensions

namespace Quic.OnCR

open EthLib.Networking.Quic.Tls

/-- CRYPTO_ERROR values for TLS alerts. The helper reports a protocol
decision through an outcome word. It never owns the handshake state. -/
def illegal : Nat := 0x12f
def malformed : Nat := 0x132
def missing : Nat := 0x16d
def mismatch : Nat := 0x128

def schemes (extension : Extension) : Nat :=
  match decodePayload .signatureAlgorithms extension with
  | .ok (.signatureAlgorithms values) => if values.contains 0x0403 then 0 else mismatch
  | _ => malformed

def decision (cr : CertificateRequest) : Nat :=
  if cr.extensions.all (fun x => Handshake.allowedExtension .certificateRequest x.kind) &&
      cr.context.isEmpty then
    match cr.extensions.find? (fun x => x.kind.val == 13) with
    | some ext => schemes ext
    | none => missing
  else illegal

/-- Handshake type 13 in the SHA-256 profile. Framing and uniqueness are
checked by ETHLIB before placement, context and algorithm negotiation. -/
def reference (body : List UInt8) : Nat :=
  match Wire.exact (readBody 32 13) body with
  | .ok (.certificateRequest cr) => decision cr
  | .error (.duplicateExtension _) => illegal
  | _ => malformed

end Quic.OnCR
