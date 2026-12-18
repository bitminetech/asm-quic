import Reference.QuicStreamRead
import Reference.QuicStreamDropRx

namespace Quic.SegmentAdd

open Quic.HeapAlloc (Bytes Write readLE)

/-- A missing interval uses a state-relative link and successor. The first
link is S_RX_HEAD, and subsequent links are R_NEXT fields. -/
structure Gap where
  link : Nat
  successor : Nat
  start : Nat
  stop : Nat
  deriving DecidableEq, Repr

structure Request where
  stream : Nat
  start : Nat
  stop : Nat
  skip : Nat
  deriving DecidableEq, Repr

def Request.count (q : Request) := q.stop - q.start
def Request.source (q : Request) (atOffset : Nat) := q.skip + (atOffset - q.start)

theorem Request.streamSpan (q : Request) (id offset : EthLib.Networking.Quic.Varint)
    (lengthPresent fin : Bool) (data : ByteArray) (lo : q.start ≤ q.stop)
    (first : offset.val = q.start) (len : data.size = q.count) :
    (EthLib.Networking.Quic.Frame.Frame.stream id (some offset) lengthPresent fin data).Valid ↔
      q.stop < StreamRead.streamLimit := by
  rw [StreamRead.ethlibStreamSpan,first,len,Request.count,Nat.add_sub_of_le lo]

def left (arena : Bytes) (node : Nat) := readLE arena (node + 8) 8
def lengthAt (arena : Bytes) (node : Nat) := readLE arena (node + 16) 8
def right (arena : Bytes) (node : Nat) := left arena node + lengthAt arena node

/-- RFC 9000 sections 2.2 and 19.8. Subtract the ordered, already held
intervals from the incoming interval. Compute all gaps on the original
arena, independently of the allocation order and copied bytes. -/
def gaps (arena : Bytes) (stop : Nat) : List Nat → Nat → Nat → List Gap
  | [], link, start => if start < stop then [⟨link,0,start,stop⟩] else []
  | n :: rest, link, start =>
    if start < stop then
      let tail := gaps arena stop rest n (max start (right arena n))
      if start < left arena n then ⟨link,n,start,min stop (left arena n)⟩ :: tail
      else tail
    else []

def Gap.length (g : Gap) := g.stop - g.start
def Gap.requested (g : Gap) := 24 + g.length

/-- R_NEXT, R_OFFSET and R_LEN precede the payload. Only the predecessor
link and the newly allocated record are changed after allocation. -/
def Gap.headers (g : Gap) (node : Nat) (arena : Bytes) : Bytes :=
  (Write.mk g.link 8 node).apply
    ((Write.mk (node + 16) 8 g.length).apply
      ((Write.mk (node + 8) 8 g.start).apply
        ((Write.mk node 8 g.successor).apply arena)))

def Gap.fill (g : Gap) (q : Request) (data : Bytes) (node : Nat) (arena : Bytes) : Bytes :=
  fun i => if node + 24 ≤ i ∧ i < node + 24 + g.length then
    data (q.source g.start + (i - (node + 24)))
  else g.headers node arena i

structure Result where
  arena : Bytes
  error : Nat

/-- Heap exhaustion is a completed operation with a transport error.
Earlier successful insertions survive. -/
def publish (q : Request) (data : Bytes) : List Gap → Bytes → Result
  | [], arena => ⟨arena,0⟩
  | g :: rest, arena =>
    let allocation := HeapAlloc.result arena g.requested
    if allocation.payload = 0 then ⟨arena,1⟩ else
      publish q data rest (g.fill q data allocation.payload (allocation.after arena))

def reference (q : Request) (nodes : List Nat) (arena data : Bytes) : Result :=
  publish q data (gaps arena q.stop nodes (StreamDropRx.headField q.stream) q.start) arena

def status : BitVec 64 := 0

end Quic.SegmentAdd
