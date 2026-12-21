import Proofs.QuicStreamTellFieldStores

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

variable {initial : Bytes} {start : Nat}
set_option maxRecDepth 50000

theorem Valid.opened (v : Valid q s) (lst : PublishedList b initial m start q (afterOpen q s)) :
    Valid q (afterOpen q s) :=
  ⟨by rw [lst.source.extent];exact lst.source.packed,lst.aligned,v.peerLimit,v.peerDone,
    v.streams,v.acked,⟨v.credit.1,v.credit.2.1,⟨v.credit.2.2.1.1,v.credit.2.2.1.2⟩,v.credit.2.2.2⟩,
    v.ordered,v.extent,v.accounted⟩

theorem addConsumed {v : Address} {n : Nat} (fit : v.toNat+n < 2^64) :
    (v+BitVec.ofNat 64 n).toNat = v.toNat+n := by
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show n < 2^64 by omega),
    Nat.mod_eq_of_lt fit]

theorem Valid.received (v : Valid q s) (queue : s.queue = x::xs)
    (pos : x.offset = s.credit.stream.consumed.toNat)
    (full : n = x.data.length) (lst : PublishedList b initial m start q (received s x xs n)) :
    Valid q (received s x xs n) := by
  have ordered := v.ordered
  rw [queue,Ordered] at ordered
  have extent := (v.extent x (by rw [queue];exact List.mem_cons_self)).2
  have accounted := v.accounted
  rw [queue,List.flatMap_cons,List.length_append] at accounted
  have stream := addConsumed (v := s.credit.stream.consumed) (n := n)
    (by have := s.credit.stream.advertised.isLt;omega)
  have conn := addConsumed (v := s.credit.connection.consumed) (n := n)
    (by have := s.credit.connection.advertised.isLt;omega)
  refine ⟨by rw [lst.source.extent];exact lst.source.packed,lst.aligned,v.peerLimit,v.peerDone,
    v.streams,v.acked,⟨v.credit.1,v.credit.2.1,⟨?_,v.credit.2.2.1.2⟩,⟨?_,v.credit.2.2.2.2⟩⟩,?_,?_,?_⟩
  · change (s.credit.stream.consumed+BitVec.ofNat 64 n).toNat ≤ s.credit.stream.advertised.toNat
    omega
  · change (s.credit.connection.consumed+BitVec.ofNat 64 n).toNat ≤ s.credit.connection.advertised.toNat
    omega
  · change Ordered (s.credit.stream.consumed+BitVec.ofNat 64 n).toNat xs
    rw [stream,← pos,full]
    exact ordered.2
  · intro y hit
    exact v.extent y (by rw [queue];exact List.mem_cons_of_mem _ hit)
  · change (s.credit.connection.consumed+BitVec.ofNat 64 n).toNat + (xs.flatMap Segment.data).length ≤
      s.credit.connection.advertised.toNat
    omega

theorem Snapshot.restate {u : State} (src : Snapshot b m q s)
    (credit : u.credit = s.credit) (ack : u.ackTold = s.ackTold)
    (peer : u.peerMax = s.peerMax) (done : u.peerDone = s.peerDone) : Snapshot b m q u := by
  constructor
  · exact src.stream
  · exact src.conn
  · exact src.windowsS
  · exact src.windowsC
  · exact src.limit
  · rw [credit];exact src.flag
  · exact src.code
  · exact src.acked
  · rw [credit];exact src.cursor
  · rw [credit];exact src.finalSize
  · rw [credit];exact src.streamMax
  · rw [ack];exact src.ackTold
  · rw [credit];exact src.connFlags
  · rw [credit];exact src.connMax
  · rw [credit];exact src.consumed
  · rw [peer];exact src.peerMax
  · rw [done];exact src.peerDone

theorem Snapshot.opened (src : Snapshot b m q s) (g : Geometry p b) (ready : ListReady b m s.count 40) :
    Snapshot b (Registered.opened b m q s.count (flags s)) q (afterOpen q s) :=
  ((src.emit g (ready.taggedFrame g q)).storeFlags g (flags s &&& ~~~2)).restate rfl rfl rfl rfl

theorem Snapshot.counted (src : Snapshot b m q s) (g : Geometry p b)
    (lst : PublishedList b initial m start q s) (enough : 40 ≤ room q s)
    (positive : 0 < x.data.length) :
    Snapshot b (Registered.counted b m q s x) q (takeData s x (selectedSize q s x)) := by
  have ready := lst.source.dataReady lst.aligned enough x.data.length
  have em := ready.dataFrame g q x (selectedBounds enough positive).1
  have step := (src.emit g em).storeCursor g (s.credit.stream.consumed+BitVec.ofNat 64 (selectedSize q s x))
  exact (step.storeConsumed g (s.credit.connection.consumed+BitVec.ofNat 64 (selectedSize q s x))).restate rfl rfl rfl rfl

theorem Snapshot.detached (src : Snapshot b m q s) (g : Geometry p b)
    (lst : PublishedList b initial m start q s) (enough : 40 ≤ room q s)
    (positive : 0 < x.data.length) (xs : List Segment) :
    Snapshot b (Registered.detached b m q s x xs) q (received s x xs (selectedSize q s x)) :=
  ((src.counted g lst enough positive).storeHead g (BitVec.ofNat 64 (firstBlock xs))).restate rfl rfl rfl rfl

theorem storedHead (g : Geometry p b) (m : Bytes) {off : Nat} (fit : off < 2^64) :
    readLE (localBytes b (written m (b.stream+304) (BitVec.ofNat 64 off))) (b.layout.stream+304) 8 = off := by
  have eq := StreamFree.Registered.wordWritten_nat (mem := m) (v := b.stream+304) fit
  refine Eq.trans ?_ eq
  apply readLE_agree
  intro j hj
  have addr : (b.stream+304).toNat = b.arena.toNat+(b.layout.stream+304) :=
    g.streamAddr (d := 304) (by decide)
  simp only [localBytes,addr,Nat.add_assoc]

end Quic.StreamTell.Registered
