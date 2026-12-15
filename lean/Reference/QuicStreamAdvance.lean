import Reference.QuicStreamAcknowledged
import Reference.QuicStreamDrop

namespace Quic.StreamAdvance

open Quic.HeapAlloc
open Quic.HeapFree (allocatedBlock)
open Quic.RangesAdd (Interval active readWord)
export Quic.StreamDrop (Chain StreamSlot streamBytes headField tailField flagsField
  detach first clearTail nextOffset)

def baseField (s : Nat) := s + 88
def writtenField (s : Nat) := s + 96
def frontierField (s : Nat) := s + 112
def ranges (s : Nat) := s + 200
def frontier (s : Nat) (m : Bytes) := readWord m (frontierField s)
def pending (s : Nat) (m : Bytes) := active m (ranges s)

def bump (s : Nat) (v : BitVec 64) : Write := ⟨frontierField s, 8, v.toNat⟩
def pop (s : Nat) (m : Bytes) (v : BitVec 64) : Bytes :=
  RangesRemove.byteAfter ((bump s v).apply m) (ranges s) 0 6

/-- Use stable deletion, leaving the vacated bytes and all FIN metadata in place.
    As in StreamAcknowledged.drain, stop at the first gap. -/
def consume (s : Nat) (m : Bytes) (f : BitVec 64) : List Interval → Bytes
  | [] => m
  | r :: rs =>
    if r.start ≤ f then
      let v := if f ≤ r.stop then r.stop else f
      consume s (pop s m v) v rs
    else m

def drained (s : Nat) (m : Bytes) := consume s m (frontier s m) (pending s m)

def chunkSize (m : Bytes) (p : Nat) := readLE m (p + 8) 8
structure Queue {m : Bytes} {n : Nat} (h : Heap m n) (s : Nat) (q : List Nat) : Prop where
  slot : StreamSlot h s
  chain : Chain h s q
  bounded : readLE m (baseField s) 8 + (q.map (chunkSize m)).sum < 2^64

def boundary (s : Nat) (m : Bytes) (p : Nat) :=
  readLE m (baseField s) 8 + chunkSize m p
def advanceBase (s endPos : Nat) : Write := ⟨baseField s, 8, endPos⟩

/-- The last detach also clears the send tail. -/
def unlink (s : Nat) (m : Bytes) (p : Nat) (rest : List Nat) : Bytes :=
  let moved := (advanceBase s (boundary s m p)).apply m
  let unlinked := (detach s rest).apply moved
  if rest.isEmpty then (clearTail s).apply unlinked else unlinked

/-- Release exactly the fully acknowledged prefix in send order, using the
    current allocator after each coalescence. The first partial chunk stays. -/
inductive Retire (n s : Nat) : Bytes → List Nat → List Nat → Bytes → Prop where
  | empty (m) : Retire n s m [] [] m
  | partialChunk {m p rest} (keep : (frontier s m).toNat < boundary s m p) :
      Retire n s m (p :: rest) [] m
  | release {m p rest released final}
      (done : boundary s m p ≤ (frontier s m).toNat)
      (heap : Heap (unlink s m p rest) n)
      (owned : ∃ b, allocatedBlock heap p = some b)
      (tail : Retire n s (HeapFree.after heap p) rest released final) :
      Retire n s m (p :: rest) (p :: released) final

def finSeen (s : Nat) (m : Bytes) := (readWord m (ranges s)).getLsbD 63
def markFin (s : Nat) (m : Bytes) : Write :=
  ⟨flagsField s, 8, (readWord m (flagsField s) ||| 64).toNat⟩
def finish (s : Nat) (m : Bytes) : Bytes :=
  if finSeen s m ∧ readLE m (writtenField s) 8 ≤ (frontier s m).toNat then
    (markFin s m).apply m
  else m

def Result (n s : Nat) (m : Bytes) (queue released : List Nat) (final : Bytes) : Prop :=
  ∃ mid, Retire n s (drained s m) queue released mid ∧ final = finish s mid

def status : BitVec 64 := 0

end Quic.StreamAdvance
