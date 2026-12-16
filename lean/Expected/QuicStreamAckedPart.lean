import Expected.QuicStreamAckedInsert

namespace Quic.StreamAcked.Registered
open Quic.HeapFree.Registered (Event)
open Quic.CrxTouches.Registered (Obs)

inductive Part where
  | wrapper (e : Event)
  | range (e : Obs)

def localLog (es : List Event) := es.map Part.wrapper

end Quic.StreamAcked.Registered
