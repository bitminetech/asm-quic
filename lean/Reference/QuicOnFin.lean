import Reference.QuicFinishedMac

namespace Quic.OnFin

abbrev Input := Quic.FinishedMac.Input
abbrev Valid := Quic.FinishedMac.Valid

def decodeError : Nat := 0x100 + 50
def decryptError : Nat := 0x100 + 51

def check (expected wire : List UInt8) : Nat :=
  if wire.length = 32 then
    if wire = expected then 0 else decryptError
  else decodeError

/-- The incoming Finished contains the peer's verify_data without its handshake header.
The function reports the verification status and leaves the TLS block unchanged. -/
def reference (x : Input) (wire : List UInt8) : Nat :=
  if wire.length = 32 then check (Quic.FinishedMac.reference x).mac wire else decodeError

end Quic.OnFin
