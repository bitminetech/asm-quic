module

public import EthLib.Networking.Quic.Tls.Wire

/-! Declarations extracted verbatim from EthLib/Networking/Quic/Tls/Handshake.lean
at c8ebfeda63e6603abb6e4db4531f2888bc6b49ec. -/

@[expose] public section

namespace EthLib.Networking.Quic.Tls.Handshake

open Wire

/-- The message contexts of RFC 9846 §4.3 and RFC 9001 §8.2. -/
inductive Context where
  | clientHello | serverHello | retry | encryptedExtensions | certificateRequest | certificate
  | newSessionTicket
  deriving DecidableEq

/-- Placement of every extension recognized here, with unknown types left uninterpreted. -/
def allowedExtension (context : Context) (kind : CodePoint) : Bool :=
  let contexts := match kind.val with
    -- CH and EE: server name, max fragment length, supported groups and use SRTP.
    --
    -- Table 1 of §4.3 lists all but max fragment length (1), which the IANA registry places.
    --
    -- Table 1 also lists CR for server name, from RFC 9261.
    --
    -- The IANA registry limits this CR to the request of a client-generated authenticator.
    --
    -- So a handshake CertificateRequest still may not carry it.
    --
    -- CH and EE too: heartbeat, ALPN, and the client and server certificate types.
    --
    -- RFC 9001 §8.2: the QUIC transport parameters (57) are in CH and EE too.
    | 0 | 1 | 10 | 14 | 15 | 16 | 19 | 20 | 57 =>
      some [Context.clientHello, .encryptedExtensions]
    -- Status request and signed certificate timestamp: CH, CR and CT.
    --
    -- Table 1 lists only recommended extensions, so it omits the timestamp (18).
    --
    -- The IANA registry places it.
    | 5 | 18 => some [.clientHello, .certificateRequest, .certificate]
    -- Signature algorithms, certificate authorities and signature algorithms cert: CH and CR.
    | 13 | 47 | 50 => some [.clientHello, .certificateRequest]
    -- Padding, PSK key exchange modes and post-handshake auth: CH only.
    | 21 | 45 | 49 => some [.clientHello]
    -- Pre-shared key: CH and SH.
    | 41 => some [.clientHello, .serverHello]
    -- Early data: CH, EE and NST.
    --
    -- NST follows Table 1, though a client without resumption never parses a ticket.
    | 42 => some [.clientHello, .encryptedExtensions, .newSessionTicket]
    -- Supported versions and key share: CH, SH and HRR.
    | 43 | 51 => some [.clientHello, .serverHello, .retry]
    -- Cookie: CH and HRR.
    | 44 => some [.clientHello, .retry]
    -- OID filters: CR only.
    | 48 => some [.certificateRequest]
    -- An extension this table does not list is not recognized here.
    | _ => none
  match contexts with
  -- §4.2.2: servers MUST ignore unrecognized extensions, and clients do too here.
  | none => true
  | some contexts => context ∈ contexts

end EthLib.Networking.Quic.Tls.Handshake
