module

public import EthLib.Networking.Libp2p.TlsAlgorithm
public import EthLib.Base.List
public import EthLib.Serialization.DerValues

/-! Declarations extracted verbatim from EthLib/Networking/Libp2p/Tls.lean
at c8ebfeda63e6603abb6e4db4531f2888bc6b49ec. -/

@[expose] public section

namespace EthLib.Networking.Libp2p.Tls

open EthLib.Serialization
open EthLib.Base (ensure)

/-- An X.509 extension: its object identifier, critical flag and octet-string content. -/
structure Extension where
  oid : Oid
  critical : Bool
  value : ByteArray

/-- Read an extension, rejecting an explicit default FALSE (RFC 5280 §4.1, X.690 §11.5). -/
def readExtension (value : Der.Value) : Except TlsCertError Extension := do
  -- `Extension ::= SEQUENCE { extnID OBJECT IDENTIFIER, critical BOOLEAN DEFAULT FALSE, ... }`.
  match ← fields 0x30 value with
  -- The critical flag is absent, so it takes its default FALSE.
  | [oid, data] =>
    -- `extnValue OCTET STRING`, tag 4.
    ensure (data.tag = 4) .certificate
    return ⟨← der (Der.oid oid), false, data.content⟩
  | [oid, critical, data] =>
    ensure (data.tag = 4) .certificate
    let flag ← der (Der.boolean critical)
    -- X.690 §11.5: DER never encodes a component equal to its default, so it is TRUE.
    ensure (flag = true) .certificate
    return ⟨← der (Der.oid oid), flag, data.content⟩
  | _ => throw .certificate

/-- Read optional unique identifiers, then extensions, in their ASN.1 order. -/
def readTail (version : Nat) (tail : List Der.Value) :
    Except TlsCertError (Bool × Bool × List Extension) := do
  -- `issuerUniqueID [1] IMPLICIT UniqueIdentifier OPTIONAL`, a BIT STRING with tag 0x81.
  let (issuer, tail) ← match tail with
    | value :: rest =>
      if value.tag = 0x81 then
        -- §4.1.2.8: if present, the version MUST be v2 or v3.
        ensure (1 ≤ version) .certificate
        let _ ← der (Der.validBits value.content)
        pure (true, rest)
      else pure (false, tail)
    | [] => pure (false, [])
  -- `subjectUniqueID [2] IMPLICIT UniqueIdentifier OPTIONAL`, a BIT STRING with tag 0x82.
  let (subject, tail) ← match tail with
    | value :: rest =>
      if value.tag = 0x82 then
        -- §4.1.2.8: if present, the version MUST be v2 or v3.
        ensure (1 ≤ version) .certificate
        let _ ← der (Der.validBits value.content)
        pure (true, rest)
      else pure (false, tail)
    | [] => pure (false, [])
  -- `extensions [3] EXPLICIT Extensions OPTIONAL`, the last field.
  let extensions ← match tail with
    | [] => pure []
    | [wrapper] =>
      -- §4.1.2.9: if present, the version MUST be v3, whose value is 2.
      ensure (version = 2 ∧ wrapper.tag = 0xa3) .certificate
      -- X.690 §8.14.3: the explicit tag holds the complete encoding of one SEQUENCE.
      let sequence ← der (Der.exact 0x30 wrapper.content)
      -- `Extensions ::= SEQUENCE SIZE (1..MAX) OF Extension`.
      let values ← fields 0x30 sequence
      ensure (values ≠ []) .certificate
      let extensions ← values.mapM readExtension
      -- §4.2: a certificate MUST NOT include more than one instance of a particular extension.
      --
      -- When the check fails, some OID repeats, so the error names a real OID.
      match Base.firstRepeated (extensions.map (·.oid.data.toList)) with
      | some oid => throw (.duplicateExtension oid)
      | none => pure ()
      pure extensions
    -- Any other value after the public key does not belong to a TBSCertificate.
    | _ => throw .certificate
  return (issuer, subject, extensions)

/-- The libp2p public-key extension OID `1.3.6.1.4.1.53594.1.1`, as DER content. -/
def libp2pOid : Oid :=
  -- X.690 §8.19: 40 * 1 + 3 = 0x2b, then 6, 1, 4, 1, 53594 in base 128 as 83 a2 5a, 1 and 1.
  ⟨#[0x2b, 0x06, 0x01, 0x04, 0x01, 0x83, 0xa2, 0x5a, 0x01, 0x01]⟩

end EthLib.Networking.Libp2p.Tls
