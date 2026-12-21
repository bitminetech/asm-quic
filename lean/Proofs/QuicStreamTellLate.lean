import Proofs.QuicStreamTellLoopReady
import Proofs.QuicStreamTellNotice
import Proofs.QuicStreamTellEffects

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

inductive Late where
  | fin | reset | ack

namespace Late

def site : Late → NoticeSite
  | .fin => .fin
  | .reset => .reset
  | .ack => .ack

def size : Late → Nat
  | .fin => 24
  | _ => 32

def kind : Late → Address
  | .fin => 8
  | .reset => 9
  | .ack => 10

def notice (q : Request) (s : State) : Late → Notice
  | .fin => .fin
  | .reset => .reset q.code
  | .ack => .acked (q.acked-s.ackTold)

def header (b : Buffers) (m : Bytes) (q : Request) (count : Nat) (j : Late) :=
  written (posted b m j.kind count j.size) (actionRecord b count+16) q.stream

def record (b : Buffers) (m : Bytes) (q : Request) (s : State) (j : Late) :=
  let dst := actionRecord b s.count+24
  let head := j.header b m q s.count
  match j with
  | .fin => head
  | .reset => written head dst q.code
  | .ack => written head dst (q.acked-s.ackTold)

def offset : Late → Nat
  | .ack => 344
  | _ => 48

def value (q : Request) (s : State) : Late → Address
  | .fin => flags s ||| 8448
  | .reset => (flags s &&& ~~~8) ||| 16384
  | .ack => q.acked

def updated (b : Buffers) (m : Bytes) (q : Request) (s : State) (j : Late) :=
  written (j.record b m q s) (b.stream+BitVec.ofNat 64 j.offset) (j.value q s)

def result (q : Request) (s : State) (j : Late) :=
  let u := append s (j.notice q s)
  match j with
  | .ack => {u with ackTold := q.acked}
  | _ => setFlags u (j.value q s)

variable {j : Late} {count : Nat}

theorem sizeEq (j : Late) (q : Request) (s : State) : (j.notice q s).size = j.size := by cases j <;> rfl

theorem ready (j : Late) {initial : Bytes} {start : Nat}
    (lst : PublishedList b initial m start q s) (fits : j.size ≤ room q s) :
    ListReady b m s.count j.size :=
  lst.source.ready lst.aligned fits (by cases j <;> decide) (by cases j <;> decide)

theorem frame (data : ListReady b m s.count j.size) (g : Geometry p b) (q : Request) :
    Emission b m (j.record b m q s) s.count j.size := by
  have h := data.putField g (d := 16) (by cases j <;> decide) (data.emit g j.kind) q.stream
  cases j with
  | fin => exact h
  | reset => exact data.putField g (d := 24) (by decide) h q.code
  | ack => exact data.putField g (d := 24) (by decide) h (q.acked-s.ackTold)

theorem bytes (data : ListReady b m s.count j.size) (g : Geometry p b) (q : Request) :
    byteRun (j.record b m q s) (actionRecord b s.count).toNat
      (Notice.encode q.stream (j.notice q s)) := by
  have h := (data.header g j.kind).word (v := actionRecord b s.count + BitVec.ofNat 64 16) q.stream
    (by rw [data.atField g (by cases j <;> decide)];simp)
  cases j with
  | fin =>
    rw [notice,Notice.encode,Notice.body,List.append_nil]
    exact h
  | reset =>
    exact h.word (v := actionRecord b s.count + BitVec.ofNat 64 24) q.code
      (by rw [data.atField g (by decide)];simp)
  | ack =>
    exact h.word (v := actionRecord b s.count + BitVec.ofNat 64 24) (q.acked-s.ackTold)
      (by rw [data.atField g (by decide)];simp)

end Late

theorem Snapshot.storeAck (src : Snapshot b m q s) (g : Geometry p b) (v : Address) :
    Snapshot b (written m (b.stream+344) (v)) q
      ({s with ackTold := v}) := by
  have place := g.streamAddr (d := 344) (by decide)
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
  · exact localStore _ _ place
  · exact (localOtherWord (i := (b.layout.conn+72)) _ _ place (by omega)).trans src.connFlags
  · exact (localOtherWord (i := (b.layout.conn+2128)) _ _ place (by omega)).trans src.connMax
  · exact (localOtherWord (i := (b.layout.conn+2144)) _ _ place (by omega)).trans src.consumed
  · exact (localOtherWord (i := (b.layout.conn+2168)) _ _ place (by omega)).trans src.peerMax
  · exact (localOtherWord (i := (b.layout.conn+2176)) _ _ place (by omega)).trans src.peerDone

end Quic.StreamTell.Registered
