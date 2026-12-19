import Reference.QuicTPInt

namespace Quic.TPWrite
open EthLib.Networking.Quic

/-- The transport fields selected by the TLS extension builder. -/
structure Input where
  idle : Varint
  maxData : Varint
  streamData : Varint
  maxStreams : Varint
  server : Bool
  source : List UInt8
  original : List UInt8

structure Valid (x : Input) : Prop where
  source : x.source.length = 8
  original : x.original.length ≤ 20
  client : x.server = false → x.original = []

/-- RFC 9000 §18.2. Both the identifier and the byte count fit in one byte. -/
def opaqueField (id : Varint) (body : List UInt8) (short : body.length ≤ 20) :=
  Varint.encodeList id ++ Varint.encodeList ⟨body.length, by omega⟩ ++ body

def limits (x : Input) : List UInt8 :=
  TPInt.encode 1 x.idle ++ TPInt.encode 3 1452 ++
  TPInt.encode 4 x.maxData ++ TPInt.encode 5 x.streamData ++
  TPInt.encode 6 x.streamData ++ TPInt.encode 8 x.maxStreams

/-- RFC 9000 §18 and the pinned transport parameter policy. ETHLIB treats
    the extension as opaque. Its varint encoder frames every field. -/
def reference (x : Input) (h : Valid x) : List UInt8 :=
  limits x ++ opaqueField 12 [] (by decide) ++
  opaqueField 15 x.source (by rw [h.source];decide) ++
  if x.server then opaqueField 0 x.original h.original else []

end Quic.TPWrite
