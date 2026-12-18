import Expected.QuicPeerStreamLayout

namespace Quic.PeerStream.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open EthLib.Networking.Quic (Varint)

structure Resources (b : Buffers) (mem : Bytes) where
  layout : Layout
  id : Varint
  members : List Nat
  owner : readLE mem b.request.toNat 8 = layout.base.conn
  query : readLE mem (b.request.toNat + 8) 8 = id.val
  input : Input layout b.extent (view mem b.state) members id

def streamHead (b : Buffers) (l : Layout) := b.state + BitVec.ofNat 64 l.base.root

def lookupKey (p : Profile) (b : Buffers) (l : Layout) (id : Varint)
    (xs : List Nat) (m : Bytes) : StreamFind.Registered.Public :=
  ⟨b.lookup,b.lookupRet p,⟨b.state,streamHead b l,b.request+8,b.lookupOut p,b.childSP p⟩,
    BitVec.ofNat 64 l.base.table,BitVec.ofNat 64 id.val,slots l m xs,b.extent⟩

def expected {b : Buffers} {mem : Bytes} (a : Resources b mem) :=
  reference a.layout (view mem b.state) a.members a.id

end Quic.PeerStream.Registered
