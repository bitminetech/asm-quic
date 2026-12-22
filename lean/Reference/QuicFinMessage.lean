import Reference.QuicFinishedMac

namespace Quic.FinMessage

abbrev Input := Quic.FinishedMac.Input
abbrev Valid := Quic.FinishedMac.Valid

def header : List UInt8 := [20,0,0,32]

structure Result where
  digest : List UInt8
  message : List UInt8

/-- Handshake type Finished followed by a three-byte big-endian body length and verify_data. -/
def reference (x : Input) : Result :=
  let body := Quic.FinishedMac.reference x
  ⟨body.digest,header ++ body.mac⟩

end Quic.FinMessage
