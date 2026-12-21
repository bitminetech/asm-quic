import Proofs.QuicStreamTellOwned
import Proofs.QuicStreamFreeCell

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

structure Snapshot (b : Buffers) (m : Bytes) (q : Request) (s : State) : Prop where
  stream : streamHandle b (localBytes b m) = q.stream
  conn : connHandle b (localBytes b m) = q.connection
  windowsS : read64At (localBytes b m) 128 = q.windows.stream
  windowsC : read64At (localBytes b m) 120 = q.windows.connection
  limit : read64At (localBytes b m) 136 = BitVec.ofNat 64 q.maxStreams
  flag : read64At (localBytes b m) (b.layout.stream+48) = s.credit.stream.flags
  code : read64At (localBytes b m) (b.layout.stream+56) = q.code
  acked : read64At (localBytes b m) (b.layout.stream+112) = q.acked
  cursor : read64At (localBytes b m) (b.layout.stream+312) = s.credit.stream.consumed
  finalSize : read64At (localBytes b m) (b.layout.stream+328) = s.credit.streamFinal
  streamMax : read64At (localBytes b m) (b.layout.stream+336) = s.credit.stream.advertised
  ackTold : read64At (localBytes b m) (b.layout.stream+344) = s.ackTold
  connFlags : read64At (localBytes b m) (b.layout.conn+72) = s.credit.connection.flags
  connMax : read64At (localBytes b m) (b.layout.conn+2128) = s.credit.connection.advertised
  consumed : read64At (localBytes b m) (b.layout.conn+2144) = s.credit.connection.consumed
  peerMax : read64At (localBytes b m) (b.layout.conn+2168) = BitVec.ofNat 64 s.peerMax
  peerDone : read64At (localBytes b m) (b.layout.conn+2176) = BitVec.ofNat 64 s.peerDone

theorem Snapshot.initial (b : Buffers) (m : Bytes) (xs : List Segment) :
    Snapshot b m (readRequest b m) (readState b m xs) := by
  constructor <;> simp only [readRequest,readState,readCredit,read64At]

theorem Snapshot.handles (src : Snapshot b m q s) (g : Geometry p b) (own : Owned h tx xs) :
    HandleData b m q := by
  have bank := Installed.start p b m
  have c : b.layout.conn+4 ≤ b.extent := by have := g.conn;have := g.slot;omega
  have slot : b.layout.stream+4 ≤ b.extent := by have := g.slot;omega
  constructor
  · exact (bank.metadata g (d := 912) (by decide)).trans
      (congrArg StreamFree.word own.input.directory.header.connTable)
  · exact (bank.metadata g (d := 928) (by decide)).trans
      (congrArg StreamFree.word own.input.directory.header.streamTable)
  · unfold generation Buffers.connection
    rw [bank.generation g c]
    exact src.conn
  · unfold generation Buffers.stream
    rw [bank.generation g slot]
    exact src.stream

theorem Snapshot.front (src : Snapshot b m q s) (own : Owned h tx s.queue) : Front b m s :=
  ⟨own.input.receive.head,src.cursor,fun _ hit => own.span hit,own.contents⟩

theorem Snapshot.connWord (src : Snapshot b m q s) (g : Geometry p b) :
    wordAt m (b.connection+2144) = s.credit.connection.consumed :=
  ((Installed.start p b m).connField g (d := 2144) (by decide)).trans src.consumed

theorem Snapshot.transport (src : Snapshot b m q s) (g : Geometry p b)
    (reads : ∀ d w, (d+w ≤ heapUsedField ∨ (fixedBytes ≤ d ∧ d+w ≤ b.layout.stream+352)) →
      readLE (localBytes b t) d w = readLE (localBytes b m) d w) :
    Snapshot b t q s := by
  have := g.fixed
  have := g.slot
  have := g.conn
  have same (d : Nat) (fit : d+8 ≤ 960 ∨ (1480 ≤ d ∧ d+8 ≤ b.layout.stream+352)) :
      read64At (localBytes b t) d = read64At (localBytes b m) d :=
    congrArg (BitVec.ofNat 64) (reads _ _ fit)
  constructor
  · unfold streamHandle
    rw [reads _ _ (.inr (by unfold fixedBytes;omega))]
    exact src.stream
  · unfold connHandle
    rw [reads _ _ (.inr (by unfold fixedBytes;omega))]
    exact src.conn
  · exact (same 128 (by omega)).trans src.windowsS
  · exact (same 120 (by omega)).trans src.windowsC
  · exact (same 136 (by omega)).trans src.limit
  · exact (same (b.layout.stream+48) (by omega)).trans src.flag
  · exact (same (b.layout.stream+56) (by omega)).trans src.code
  · exact (same (b.layout.stream+112) (by omega)).trans src.acked
  · exact (same (b.layout.stream+312) (by omega)).trans src.cursor
  · exact (same (b.layout.stream+328) (by omega)).trans src.finalSize
  · exact (same (b.layout.stream+336) (by omega)).trans src.streamMax
  · exact (same (b.layout.stream+344) (by omega)).trans src.ackTold
  · exact (same (b.layout.conn+72) (by omega)).trans src.connFlags
  · exact (same (b.layout.conn+2128) (by omega)).trans src.connMax
  · exact (same (b.layout.conn+2144) (by omega)).trans src.consumed
  · exact (same (b.layout.conn+2168) (by omega)).trans src.peerMax
  · exact (same (b.layout.conn+2176) (by omega)).trans src.peerDone

theorem Snapshot.release (src : Snapshot b m q s) (g : Geometry p b)
    (slot : b.layout.stream+352 ≤ h.start) (pick : allocatedBlock h off = some a) :
    Snapshot b (freedMemory b h off) q s :=
  src.transport g (fun _ _ hit => releaseField pick (by omega))

theorem Emission.localView {count size : Nat} (em : Emission b m t count size)
    (g : Geometry p b) : ∀ i < b.extent, localBytes b t i = localBytes b m i := by
  intro i hi
  have addr : (b.arena + BitVec.ofNat 64 i).toNat = b.arena.toNat+i :=
    HeapAlloc.Registered.offset_nat g.state (w := 1) hi (by decide)
  have eq := em.state g (b.arena + BitVec.ofNat 64 i)
    (by simp only [Region.Contains,Buffers.state,addr];omega)
  rwa [addr] at eq

theorem Snapshot.emit {count size : Nat} (src : Snapshot b m q s) (g : Geometry p b)
    (em : Emission b m t count size) : Snapshot b t q s := by
  apply src.transport g
  intro d w hit
  apply view_read (em.localView g)
  have := g.fixed
  have := g.slot
  have := g.conn
  unfold heapUsedField at hit
  omega

variable {v val : Address} {d i w : Nat}

theorem localStore (m : Bytes) (val : Address) (place : v.toNat = b.arena.toNat+d) :
    read64At (localBytes b (written m v val)) d = val := by
  refine Eq.trans ?_ (StreamFree.Registered.wordWritten m v val)
  unfold read64At wordAt
  apply congrArg (BitVec.ofNat 64)
  apply readLE_agree
  intro j hj
  rw [localBytes,place,Nat.add_assoc]

theorem localOther (m : Bytes) (val : Address) (place : v.toNat = b.arena.toNat+d)
    (away : i+w ≤ d ∨ d+8 ≤ i) :
    readLE (localBytes b (written m v val)) i w = readLE (localBytes b m) i w := by
  apply readLE_agree
  intro j hj
  exact if_neg (by simp only [place];omega)

theorem localOtherWord (m : Bytes) (val : Address) (place : v.toNat = b.arena.toNat+d)
    (away : i+8 ≤ d ∨ d+8 ≤ i) :
    read64At (localBytes b (written m v val)) i = read64At (localBytes b m) i :=
  congrArg (BitVec.ofNat 64) (localOther m val place away)

end Quic.StreamTell.Registered
