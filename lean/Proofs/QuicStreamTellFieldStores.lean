import Proofs.QuicStreamTellSnapshot

namespace Quic.StreamTell.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes Heap Block readLE blockBytes headerBytes fixedBytes heapUsedField)
open Quic.HeapFree (allocatedBlock allocatedBlock_spec payloadOffset)
open Quic.StreamFree.Registered (written wordAt)
open Quic.StreamDropRx (readLE_agree view_read heapAfterRelease release_preserves_other_block)

set_option maxHeartbeats 2500000

variable {p : Profile} {b : Buffers} {m t u : Bytes} {q : Request} {s : State}
    {x : Segment} {xs : List Segment} {tx : List Nat} {n off : Nat} {a : Block}
    {h : Heap (localBytes b m) b.extent} {k : Heap (localBytes b t) b.extent}

set_option maxRecDepth 50000

theorem Snapshot.storeFlags (src : Snapshot b m q s) (g : Geometry p b) (v : Address) :
    Snapshot b (written m (b.stream+48) (v)) q
      (setFlags s v) := by
  have place := g.streamAddr (d := 48) (by decide)
  have := g.fixed
  have := g.conn
  have := g.slot
  constructor
  · unfold streamHandle
    erw [localOther _ _ place (by omega)]
    exact src.stream
  · unfold connHandle
    erw [localOther _ _ place (by omega)]
    exact src.conn
  · exact (localOtherWord (i := 128) _ _ place (by omega)).trans src.windowsS
  · exact (localOtherWord (i := 120) _ _ place (by omega)).trans src.windowsC
  · exact (localOtherWord (i := 136) _ _ place (by omega)).trans src.limit
  · exact localStore _ _ place
  · exact (localOtherWord (i := (b.layout.stream+56)) _ _ place (by omega)).trans src.code
  · exact (localOtherWord (i := (b.layout.stream+112)) _ _ place (by omega)).trans src.acked
  · exact (localOtherWord (i := (b.layout.stream+312)) _ _ place (by omega)).trans src.cursor
  · exact (localOtherWord (i := (b.layout.stream+328)) _ _ place (by omega)).trans src.finalSize
  · exact (localOtherWord (i := (b.layout.stream+336)) _ _ place (by omega)).trans src.streamMax
  · exact (localOtherWord (i := (b.layout.stream+344)) _ _ place (by omega)).trans src.ackTold
  · exact (localOtherWord (i := (b.layout.conn+72)) _ _ place (by omega)).trans src.connFlags
  · exact (localOtherWord (i := (b.layout.conn+2128)) _ _ place (by omega)).trans src.connMax
  · exact (localOtherWord (i := (b.layout.conn+2144)) _ _ place (by omega)).trans src.consumed
  · exact (localOtherWord (i := (b.layout.conn+2168)) _ _ place (by omega)).trans src.peerMax
  · exact (localOtherWord (i := (b.layout.conn+2176)) _ _ place (by omega)).trans src.peerDone

theorem Snapshot.storeCursor (src : Snapshot b m q s) (g : Geometry p b) (v : Address) :
    Snapshot b (written m (b.stream+312) (v)) q
      ({s with credit := {s.credit with stream := {s.credit.stream with consumed := v}}}) := by
  have place := g.streamAddr (d := 312) (by decide)
  have := g.fixed
  have := g.conn
  have := g.slot
  constructor
  · unfold streamHandle
    erw [localOther _ _ place (by omega)]
    exact src.stream
  · unfold connHandle
    erw [localOther _ _ place (by omega)]
    exact src.conn
  · exact (localOtherWord (i := 128) _ _ place (by omega)).trans src.windowsS
  · exact (localOtherWord (i := 120) _ _ place (by omega)).trans src.windowsC
  · exact (localOtherWord (i := 136) _ _ place (by omega)).trans src.limit
  · exact (localOtherWord (i := (b.layout.stream+48)) _ _ place (by omega)).trans src.flag
  · exact (localOtherWord (i := (b.layout.stream+56)) _ _ place (by omega)).trans src.code
  · exact (localOtherWord (i := (b.layout.stream+112)) _ _ place (by omega)).trans src.acked
  · exact localStore _ _ place
  · exact (localOtherWord (i := (b.layout.stream+328)) _ _ place (by omega)).trans src.finalSize
  · exact (localOtherWord (i := (b.layout.stream+336)) _ _ place (by omega)).trans src.streamMax
  · exact (localOtherWord (i := (b.layout.stream+344)) _ _ place (by omega)).trans src.ackTold
  · exact (localOtherWord (i := (b.layout.conn+72)) _ _ place (by omega)).trans src.connFlags
  · exact (localOtherWord (i := (b.layout.conn+2128)) _ _ place (by omega)).trans src.connMax
  · exact (localOtherWord (i := (b.layout.conn+2144)) _ _ place (by omega)).trans src.consumed
  · exact (localOtherWord (i := (b.layout.conn+2168)) _ _ place (by omega)).trans src.peerMax
  · exact (localOtherWord (i := (b.layout.conn+2176)) _ _ place (by omega)).trans src.peerDone

theorem Snapshot.storeConsumed (src : Snapshot b m q s) (g : Geometry p b) (v : Address) :
    Snapshot b (written m (b.connection+2144) (v)) q
      ({s with credit := {s.credit with connection := {s.credit.connection with consumed := v}}}) := by
  have place := g.connAddr (d := 2144) (by decide)
  have := g.fixed
  have := g.conn
  have := g.slot
  constructor
  · unfold streamHandle
    erw [localOther _ _ place (by omega)]
    exact src.stream
  · unfold connHandle
    erw [localOther _ _ place (by omega)]
    exact src.conn
  · exact (localOtherWord (i := 128) _ _ place (by omega)).trans src.windowsS
  · exact (localOtherWord (i := 120) _ _ place (by omega)).trans src.windowsC
  · exact (localOtherWord (i := 136) _ _ place (by omega)).trans src.limit
  · exact (localOtherWord (i := (b.layout.stream+48)) _ _ place (by omega)).trans src.flag
  · exact (localOtherWord (i := (b.layout.stream+56)) _ _ place (by omega)).trans src.code
  · exact (localOtherWord (i := (b.layout.stream+112)) _ _ place (by omega)).trans src.acked
  · exact (localOtherWord (i := (b.layout.stream+312)) _ _ place (by omega)).trans src.cursor
  · exact (localOtherWord (i := (b.layout.stream+328)) _ _ place (by omega)).trans src.finalSize
  · exact (localOtherWord (i := (b.layout.stream+336)) _ _ place (by omega)).trans src.streamMax
  · exact (localOtherWord (i := (b.layout.stream+344)) _ _ place (by omega)).trans src.ackTold
  · exact (localOtherWord (i := (b.layout.conn+72)) _ _ place (by omega)).trans src.connFlags
  · exact (localOtherWord (i := (b.layout.conn+2128)) _ _ place (by omega)).trans src.connMax
  · exact localStore _ _ place
  · exact (localOtherWord (i := (b.layout.conn+2168)) _ _ place (by omega)).trans src.peerMax
  · exact (localOtherWord (i := (b.layout.conn+2176)) _ _ place (by omega)).trans src.peerDone

theorem Snapshot.storeHead (src : Snapshot b m q s) (g : Geometry p b) (v : Address) :
    Snapshot b (written m (b.stream+304) (v)) q
      (s) := by
  have place := g.streamAddr (d := 304) (by decide)
  have := g.fixed
  have := g.conn
  have := g.slot
  constructor
  · unfold streamHandle
    erw [localOther _ _ place (by omega)]
    exact src.stream
  · unfold connHandle
    erw [localOther _ _ place (by omega)]
    exact src.conn
  · exact (localOtherWord (i := 128) _ _ place (by omega)).trans src.windowsS
  · exact (localOtherWord (i := 120) _ _ place (by omega)).trans src.windowsC
  · exact (localOtherWord (i := 136) _ _ place (by omega)).trans src.limit
  · exact (localOtherWord (i := (b.layout.stream+48)) _ _ place (by omega)).trans src.flag
  · exact (localOtherWord (i := (b.layout.stream+56)) _ _ place (by omega)).trans src.code
  · exact (localOtherWord (i := (b.layout.stream+112)) _ _ place (by omega)).trans src.acked
  · exact (localOtherWord (i := (b.layout.stream+312)) _ _ place (by omega)).trans src.cursor
  · exact (localOtherWord (i := (b.layout.stream+328)) _ _ place (by omega)).trans src.finalSize
  · exact (localOtherWord (i := (b.layout.stream+336)) _ _ place (by omega)).trans src.streamMax
  · exact (localOtherWord (i := (b.layout.stream+344)) _ _ place (by omega)).trans src.ackTold
  · exact (localOtherWord (i := (b.layout.conn+72)) _ _ place (by omega)).trans src.connFlags
  · exact (localOtherWord (i := (b.layout.conn+2128)) _ _ place (by omega)).trans src.connMax
  · exact (localOtherWord (i := (b.layout.conn+2144)) _ _ place (by omega)).trans src.consumed
  · exact (localOtherWord (i := (b.layout.conn+2168)) _ _ place (by omega)).trans src.peerMax
  · exact (localOtherWord (i := (b.layout.conn+2176)) _ _ place (by omega)).trans src.peerDone

end Quic.StreamTell.Registered
