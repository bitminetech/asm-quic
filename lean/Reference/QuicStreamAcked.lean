import Reference.QuicStreamAdvance
import Reference.QuicStreamLost

namespace Quic.StreamAcked

open Quic.HeapAlloc (Bytes Heap readLE)
open Quic.RangesAdd (Interval readWord)
open Quic.StreamAdvance

structure Request where
  stream : Nat
  start : BitVec 64
  length : BitVec 64
  fin : BitVec 64

def requestAt (m : Bytes) (addr : Nat) : Request :=
  ⟨(readWord m addr).toNat, readWord m (addr+8), readWord m (addr+16), readWord m (addr+24)⟩

def Request.incoming (q : Request) : Interval := ⟨q.start,q.start + q.length⟩

def reset (m : Bytes) (s : Nat) := (readWord m (flagsField s)).getLsbD 11

/-- The live stream has already consumed every interval up to its current
    frontier. Loss ranges are allowed to include retransmittable gaps. -/
def Canonical (f : BitVec 64) (rs : List Interval) : Prop :=
  RangesAdd.wellFormed rs ∧ rs.length ≤ 6 ∧ ∀ r ∈ rs, f < r.start

def Permitted (m : Bytes) (q : Request) : Prop :=
  q.start.toNat + q.length.toNat < 2^64 ∧ (q.fin = 0 ∨ q.fin = 1) ∧
  Canonical (frontier q.stream m) (pending q.stream m) ∧
  RangesAdd.wellFormed (RangesAdd.active m (q.stream+128)) ∧
  RangesRemove.count m (q.stream+128) ≤ 4

/-- The logical ACK set is independent of how the bounded array is updated. -/
def acknowledged (m : Bytes) (q : Request) :=
  StreamAcknowledged.acknowledge (frontier q.stream m) (pending q.stream m) q.incoming

/-- FIN and the final byte can be acknowledged independently. Keep the
    marker in the high bit of the range-list header even on overflow. -/
def mark (m : Bytes) (q : Request) : Bytes :=
  if q.fin = 0 then m else
  let s := q.stream
  let flags := readWord m (flagsField s) ||| 32
  let header := readWord m (ranges s) ||| (1 <<< 63)
  (HeapAlloc.Write.mk (ranges s) 8 header.toNat).apply
    ((HeapAlloc.Write.mk (flagsField s) 8 flags.toNat).apply m)

def add (m : Bytes) (s : Nat) (r : Interval) : Bytes :=
  match (RangesAdd.plan (pending s m) ⟨r,6⟩).2 with
  | none => m
  | some op => op.byteAfter m (ranges s) (RangesRemove.count m (ranges s))

def truncate (m : Bytes) (s : Nat) : Bytes :=
  (HeapAlloc.Write.mk (ranges s) 1 5).apply m

def lastSlot (m : Bytes) (s : Nat) :=
  RangesAdd.entryAt m (RangesRemove.slotAddress (ranges s) 5)

/-- Stage the exact list for prefix consumption. If there is a seventh
    disjoint interval, keep the earlier six and return the omitted one. -/
def prepare (m : Bytes) (s : Nat) (r : Interval) : Bytes × Option Interval :=
  if (RangesAdd.plan (pending s m) ⟨r,6⟩).1 = 1 then
    let f := frontier s m
    if r.start ≤ f then ((bump s (if f ≤ r.stop then r.stop else f)).apply m,none)
    else
      let last := lastSlot m s
      if r.start < last.start then (add (truncate m s) s r,some last)
      else (m,some r)
  else (add m s r,none)

def retry (m : Bytes) (s : Nat) (omitted : Option Interval) : Bytes :=
  match omitted with
  | none => m
  | some r => StreamLost.update m s (StreamLost.stateAt m s) ⟨r.start,r.stop,0⟩

/-- Include the complete byte result as well as the logical range policy.
    A reset stream ignores the ACK. -/
def Result (extent : Nat) (q : Request) (m : Bytes) (queue released : List Nat)
    (out : Bytes) : Prop :=
  if reset m q.stream then released = [] ∧ out = m
  else
    let (staged,omitted) := prepare (mark m q) q.stream q.incoming
    ∃ advanced, StreamAdvance.Result extent q.stream staged queue released advanced ∧
      out = retry advanced q.stream omitted ∧
      frontier q.stream out = (acknowledged m q).frontier ∧
      pending q.stream out = (acknowledged m q).retained ∧
      omitted.toList = (acknowledged m q).retransmit

def status : BitVec 64 := 0

end Quic.StreamAcked
