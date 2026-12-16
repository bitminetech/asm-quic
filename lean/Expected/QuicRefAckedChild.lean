import Expected.QuicRefAckedSites

namespace Quic.RefAcked.Registered
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)

def streamBuffers {pr : Profile} {l : Load pr} (d : Children l) (p : Buffers) :
    StreamAcked.Registered.Buffers :=
  ⟨(d.load .stream).actualEntry,p.state,p.arg pr,p.childSP pr,continuation (d.load .stream),p.extent⟩

structure StreamCode {pr : Profile} {l : Load pr} (d : Children l) (p : Buffers) : Prop where
  valid : ((streamBuffers d p).code pr).Valid
  state : p.ram.Disjoint ((streamBuffers d p).code pr)
  stack : (p.stackRead pr).Disjoint ((streamBuffers d p).code pr)
  separate : (p.code pr).Disjoint ((streamBuffers d p).code pr)

open Quic.HeapAlloc (Bytes readLE)
open Quic.StreamAdvance

def streamKey {p : Buffers} {orig : Bytes} (a : Input orig p)
    (c : StreamAcked.Registered.Buffers) (q : StreamAcked.Request) : StreamAcked.Registered.Public :=
  let m := stateBytes orig p
  let s := q.stream
  ⟨c,q,a.offsets,a.offsets.map (chunkSize m),
    readLE m (baseField s) 8,readLE m (writtenField s) 8,
    frontier s m,pending s m,finSeen s m,
    StreamAcked.reset m s,RangesAdd.active m (s+128),a.heap.start,a.heap.top,
    (· ∈ a.heap.blocks),a.heap.freeList⟩

end Quic.RefAcked.Registered
