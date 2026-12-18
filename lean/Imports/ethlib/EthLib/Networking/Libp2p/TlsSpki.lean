module

public import EthLib.Networking.Libp2p.TlsAlgorithm
public import EthLib.Serialization.DerValues

/-! Declarations extracted verbatim from EthLib/Networking/Libp2p/Tls.lean
at c8ebfeda63e6603abb6e4db4531f2888bc6b49ec. -/

@[expose] public section

namespace EthLib.Networking.Libp2p.Tls

/-- id-ecPublicKey, `1.2.840.10045.2.1` (RFC 5480 §2.1.1). -/
def ecPublicKeyOid : Oid :=
  -- X.690 §8.19: 0x2a for 1.2, 840 as 86 48, 10045 as ce 3d, then 2 and 1.
  ⟨#[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01]⟩

/-- prime256v1, the P-256 named curve `1.2.840.10045.3.1.7` (RFC 5480 §2.1.1.1). -/
def p256Oid : Oid :=
  -- X.690 §8.19: 0x2a for 1.2, 840 as 86 48, 10045 as ce 3d, then 3, 1 and 7.
  ⟨#[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07]⟩

end EthLib.Networking.Libp2p.Tls
