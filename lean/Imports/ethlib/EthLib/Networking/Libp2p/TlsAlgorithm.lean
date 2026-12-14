module

public import EthLib.Networking.Libp2p.Tls
public import EthLib.Serialization.DerValues

/-! Declarations extracted verbatim from EthLib/Networking/Libp2p/Tls.lean
at c8ebfeda63e6603abb6e4db4531f2888bc6b49ec. -/

@[expose] public section

namespace EthLib.Networking.Libp2p.Tls

/-- An object identifier in its DER content encoding. -/
abbrev Oid := ByteArray

open EthLib.Serialization
open EthLib.Base (ensure)

/-- Lift a DER reader's error to the certificate boundary. -/
def der {α : Type} (value : Except Der.Error α) : Except TlsCertError α :=
  value.mapError .der

/-- Children of a value with the expected tag. -/
def fields (tag : UInt8) (value : Der.Value) : Except TlsCertError (List Der.Value) := do
  -- X.690 §8.1.2: the identifier octet encodes the tag that the place in the structure gives.
  ensure (value.tag = tag) .certificate
  -- X.690 §§8.9.2, 8.10.2 and 8.12.2: the contents are complete encodings of the components.
  der (Der.children value.content)

/-- An AlgorithmIdentifier with at most one parameter (RFC 5280 §4.1.1.2). -/
def readAlgorithm (value : Der.Value) : Except TlsCertError (Oid × ByteArray) := do
  -- `AlgorithmIdentifier ::= SEQUENCE { algorithm OBJECT IDENTIFIER, parameters ANY ... }`.
  match ← fields 0x30 value with
  -- The parameters are OPTIONAL: absent, they are returned empty.
  | [oid] => return (← der (Der.oid oid), .empty)
  -- Present, they are one DER value, kept in its encoding for the algorithm to read.
  | [oid, parameter] =>
    let _ ← der (Der.validate parameter)
    return (← der (Der.oid oid), parameter.encoded)
  | _ => throw .certificate

/-- ecdsa-with-SHA256, `1.2.840.10045.4.3.2` (RFC 5758 §3.2). -/
def ecdsaSha256Oid : Oid :=
  -- X.690 §8.19: 0x2a for 1.2, 840 as 86 48, 10045 as ce 3d, then 4, 3 and 2.
  ⟨#[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x02]⟩

end EthLib.Networking.Libp2p.Tls
