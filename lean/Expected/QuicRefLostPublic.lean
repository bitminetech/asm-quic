import Expected.QuicRefLostRouting
import Expected.QuicRefLostLossLink

namespace Quic.RefLost.Registered
open Quic.Baseline (Address)
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes readLE)
open Quic.RangesAdd (readWord)
open Quic.RefAcked (slotWords lookup)

inductive Disclosure where
  | ignored
  | retire
  | advertise
  | crypto (key : Space.Registered.Public) (ptr : Address) (gone lt : Bool)
  | stale (query : RefStream.Registered.Public)
  | flag (query : RefStream.Registered.Public) (ptr : Address)
  | stream (query : RefStream.Registered.Public) (k : StreamLoss.Registered.Public)

structure Public where
  buffers : Buffers
  frame : Address
  tag : UInt8
  conn : Address
  choice : Disclosure

def streamLayout (pr : Profile) (p : Buffers) (slot : Address) : StreamLoss.Registered.Buffers :=
  ⟨p.entry + BitVec.ofNat 64 (Site.stream.target pr),
    RangesAdd.Registered.linkedEntry pr + (p.entry - (linkMap pr).entry),
    p.state+slot,p.arg pr,p.childSP pr,p.entry + BitVec.ofNat 64 (Site.stream.resume pr)⟩

def lossKey (pr : Profile) (p : Buffers) (m : Bytes) (off : Address) (q : StreamLost.Request) :
    StreamLoss.Registered.Public :=
  let s := StreamLost.stateAt m off.toNat
  ⟨streamLayout pr p off,s.reset,s.acks.getLsbD 63,s.acknowledged,q,RangesAdd.active m (off.toNat+128)⟩

def disclose (dest : Route) (slot : Address) (query : RefStream.Registered.Public)
    (ptr : Address) (loss : StreamLoss.Registered.Public) (pn : Space.Registered.Public)
    (spacePtr : Address) (gone lt : Bool) : Disclosure :=
  match dest with
  | .lookup mask => if slot = 0 then .stale query
    else if mask = 0 then .stream query loss else .flag query ptr
  | .crypto => .crypto pn spacePtr gone lt
  | .advertise _ => .advertise
  | .retire => .retire
  | .ignore => .ignored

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
  let r := request orig p
  let conn := p.state + r.conn
  let pn : Space.Registered.Public := ⟨start .space,p.request+16,p.arg pr,p.childSP pr,back .space⟩
  ⟨p,p.state+off,tag,conn,disclose (route tag) slot query (p.state+slot+48)
    (lossKey pr p m slot (lossRequest m off.toNat)) pn
    (conn + BitVec.ofNat 64 (RecordGone.spaceOffset r.space.toNat))
    ((readWord m r.spaceBase).getLsbD 2) (decide (first m off.toNat < readWord m (r.spaceBase+384)))⟩

end Quic.RefLost.Registered