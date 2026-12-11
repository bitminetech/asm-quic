module

public import EthLib.Base.Except
public import EthLib.Serialization.Der

@[expose] public section

namespace EthLib.Networking.Libp2p.Tls


open EthLib.Serialization
open EthLib.Base (ensure)

/-- Certificate parsing or a required libp2p authentication check failed. -/
inductive TlsCertError where
  /-- The DER reader rejected the bytes. -/
  | der (error : Der.Error)
  /-- A DER value does not have the shape that X.509 gives its place (RFC 5280 §4.1). -/
  | certificate
  /-- The time `now` is outside the validity period from `notBefore` to `notAfter`. -/
  | validity (now : Nat) (notBefore notAfter : Int)
  /-- The chain holds `count` certificates, not exactly one. -/
  | chain (count : Nat)
  /-- The certificate has no libp2p extension. -/
  | missingExtension
  /-- The extension with the OID bytes `oid` occurs more than once. -/
  | duplicateExtension (oid : List UInt8)
  /-- The extension with the OID bytes `oid` is critical, and only the libp2p one is understood. -/
  | criticalExtension (oid : List UInt8)
  /-- A unique identifier is present, and the policy rejects it. -/
  | uniqueId
  /-- An algorithm is unsupported, disabled by the policy, or inconsistent in the certificate. -/
  | algorithm
  /-- A public key is not a valid key of its type. -/
  | publicKey
  /-- The self-signature of the certificate does not verify. -/
  | selfSignature
  /-- The host signature of the libp2p extension does not verify. -/
  | hostSignature
  /-- The certificate authenticates another peer than the expected one. -/
  | peerId
  deriving Repr, DecidableEq
/-- Decimal ASCII digits, used by the certificate time formats. -/
def decimal (bytes : List UInt8) : Except TlsCertError Nat :=
  bytes.foldlM (fun n byte => do
    -- X.680 §§46.3 and 47.3: each character is one of the digits 0 to 9, 0x30 to 0x39.
    ensure (48 ≤ byte.toNat ∧ byte.toNat ≤ 57) .certificate
    -- The digits read most significant first.
    return n * 10 + (byte.toNat - 48)) 0

end EthLib.Networking.Libp2p.Tls
