import Expected.QuicRefAckedChild
import Expected.QuicRefAckedOutcome
import Expected.QuicRefStreamContract
import Expected.QuicStreamResetAckedContract

namespace Quic.RefAcked.Registered
open Quic.Baseline (Address)
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes readLE)
open Quic.RangesAdd (readWord)

inductive Disclosure where
  | ignored
  | stale (query : RefStream.Registered.Public)
  | reset (query : RefStream.Registered.Public) (mark : Put24.Contract.Public)
  | stream (query : RefStream.Registered.Public) (stream : StreamAcked.Registered.Public)

structure Public where
  buffers : Buffers
  frame : Address
  tag : UInt8
  route : Disclosure

def streamLayout (pr : Profile) (p : Buffers) : StreamAcked.Registered.Buffers :=
  ⟨p.entry + BitVec.ofNat 64 (Site.stream.target pr),p.state,p.arg pr,p.childSP pr,
    p.entry + BitVec.ofNat 64 (Site.stream.resume pr),p.extent⟩

def publicKey (pr : Profile) {orig : Bytes} {p : Buffers} (a : Input orig p) : Public :=
  let m := stateBytes orig p
  let off := refOffset orig p
  let tag := m off.toNat
  let start := fun k : Site => p.entry + BitVec.ofNat 64 (k.target pr)
  let back := fun k : Site => p.entry + BitVec.ofNat 64 (k.resume pr)
  let slot := lookup m off.toNat
  let index := BitVec.ofNat 32 (readLE m (off.toNat+4) 4)
  let addr := RefStream.selected (readWord m 928) index
  let path := RefStream.path (readWord m 936) index (slotWords m addr).1
    (BitVec.ofNat 16 (readLE m addr.toNat 2)) (BitVec.ofNat 16 (readLE m (off.toNat+2) 2))
  let query : RefStream.Registered.Public :=
    ⟨start .find,p.state,p.request,p.arg pr,p.childSP pr,back .find,off,addr,path⟩
  let flags := p.state + slot + 48
  let mark : Put24.Contract.Public := ⟨start .reset,flags,flags,p.childSP pr,back .reset⟩
  let q := streamRequest m off.toNat slot.toNat
  ⟨p,p.state + off,tag,
    if tag = 2 ∨ tag = 7 then
      if slot = 0 then .stale query
      else if tag = 7 then .reset query mark
      else .stream query (streamKey a (streamLayout pr p) q)
    else .ignored⟩

end Quic.RefAcked.Registered
