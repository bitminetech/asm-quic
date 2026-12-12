import EthLib.Networking.Quic.Packet

namespace Quic.OnVN

abbrev Word := BitVec 64

structure Connection where
  role : Word
  state : Word
  flags : Word
  error : Word
  reason : Word
  ptoCount : Word
  lossAt : Word
  closeAt : Word
  pingAt : Word
  deriving DecidableEq, Repr

/-- RFC 9000 §6.2 and §17.2.1, with the repository's v1-only dial and
immediate DIAL_FAILED lifecycle. The input is the complete Supported Version
field after the datagram handler has parsed the invariant header and routed
the destination connection ID. -/
def reference (wire : List UInt8) (conn : Connection) : Word × Connection :=
  (0, if conn.role = 0 ∧ conn.state = 1 ∧ (conn.flags &&& 6144) = 0 then
    match EthLib.Networking.Quic.Packet.versions wire with
    | .error _ | .ok [] => conn
    | .ok versions =>
      if versions.contains 1 then conn
      else
        { conn with
          state := 4
          flags := (conn.flags ||| 4) &&& ~~~512
          error := 0
          reason := 7
          ptoCount := 0
          lossAt := -1
          closeAt := 0
          pingAt := -1 }
  else conn)

end Quic.OnVN
