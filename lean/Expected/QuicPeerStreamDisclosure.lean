import Expected.QuicPeerStreamPlan

namespace Quic.PeerStream.Registered

open Quic.HeapAlloc

def SameVacancies (l : Layout) (x y : Bytes) :=
  ∀ i < l.count, (readLE x (l.base.slot i + 4) 4 = 0 ↔ readLE y (l.base.slot i + 4) 4 = 0)

structure Public {b d : Buffers} {x y : Bytes} (r : Resources b x) (q : Resources d y) : Prop where
  buffers : b = d
  layout : r.layout = q.layout
  query : r.id = q.id
  list : slots r.layout (view x b.state) r.members = slots q.layout (view y d.state) q.members
  params : ∀ i ∈ [16,2152,2160,2168],
    readLE (view x b.state) (r.layout.base.conn + i) 8 =
    readLE (view y d.state) (q.layout.base.conn + i) 8
  vacant : SameVacancies r.layout (view x b.state) (view y d.state)

end Quic.PeerStream.Registered
