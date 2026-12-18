import Reference.QuicPeerStream
import Reference.QuicStreamDrop
import Reference.QuicSegmentAdd
import Requirements.QuicRxLimits

namespace Quic.OnStreamFrame

open Quic.HeapAlloc
open EthLib.Networking.Quic (Varint)
open EthLib.Networking.Quic.Frame (Frame)

/-- Decoded STREAM fields and the offset of the first payload byte within
the aligned data buffer. The end offset is evaluated before narrowing. -/
structure Span where
  offset : Nat
  count : Nat
  skip : Nat
  fin : Nat
  deriving DecidableEq, Repr

def Span.stop (q : Span) := q.offset + q.count

theorem Span.streamSpan (q : Span) (id offset : Varint) (lengthPresent : Bool)
    (data : ByteArray) (first : offset.val = q.offset) (len : data.size = q.count) :
    (Frame.stream id (some offset) lengthPresent (q.fin != 0) data).Valid ↔
      q.stop < StreamRead.streamLimit := by
  rw [StreamRead.ethlibStreamSpan,first,len,Span.stop]

def credit (m : Bytes) (conn stream : Nat) : RxLimits.ReceiveState :=
  let word := fun off => BitVec.ofNat 64 (readLE m off 8)
  ⟨word (stream + RxLimits.streamSeenOffset), word (stream + RxLimits.streamFinalOffset),
   word (stream + RxLimits.streamMaxOffset), word (conn + RxLimits.connectionSeenOffset),
   word (conn + RxLimits.connectionMaxOffset)⟩

def declaration (size : Span) : RxLimits.Request := ⟨BitVec.ofNat 64 size.stop, BitVec.ofNat 64 size.fin⟩

def limits (o : PeerStream.Outcome) (conn : Nat) (size : Span) :=
  RxLimits.reference (credit o.arena conn o.offset) (declaration size)

def checkSize (o : PeerStream.Outcome) : Prop :=
  o.offset ≠ 0 ∧ StreamDrop.receiveDone o.arena o.offset = false

instance (o : PeerStream.Outcome) : Decidable (checkSize o) := by unfold checkSize; infer_instance

def accepted (o : PeerStream.Outcome) (conn : Nat) (size : Span) :=
  checkSize o ∧ (limits o conn size).decision = .accepted

instance (o : PeerStream.Outcome) (conn : Nat) (size : Span) :
    Decidable (accepted o conn size) := by unfold accepted; infer_instance

def transport (o : PeerStream.Outcome) (conn : Nat) (size : Span) : Nat :=
  if checkSize o then (limits o conn size).decision.transportError.toNat else o.error

/-- RFC 9000 §§4.1 and 4.5. On acceptance account for the received extent
    exactly once, using the receive-credit reference for the new totals. -/
def credited (o : PeerStream.Outcome) (conn : Nat) (size : Span) : Bytes :=
  let q := (limits o conn size).state
  let seen : Write := ⟨o.offset + RxLimits.streamSeenOffset, 8, q.streamSeen.toNat⟩
  let charged : Write := ⟨conn + RxLimits.connectionSeenOffset, 8, q.connectionSeen.toNat⟩
  let final : Write := ⟨o.offset + RxLimits.streamFinalOffset, 8, q.streamFinal.toNat⟩
  let updated := charged.apply (seen.apply o.arena)
  if (declaration size).declaresFinal ≠ 0 then final.apply updated else updated

/-- RFC 9000 §§2.2, 4.5 and 19.8. Never enqueue bytes that have already
been delivered. Clipping the prefix advances the data cursor by the same
number of bytes. -/
def clipped (m : Bytes) (stream : Nat) (q : Span) : SegmentAdd.Request :=
  let start := max q.offset (readLE m (stream + 312) 8)
  ⟨stream, start, q.stop, q.skip + (start - q.offset)⟩

structure Result where
  arena : Bytes
  error : Nat
  offset : Nat

/-- Give the insertion reference just the two independently bounded inputs.
No output, stack or adjacent arena bytes occur outside those views. -/
def bounded (n : Nat) (m : Bytes) : Bytes := fun i => if i < n then m i else 0

def receive (n len : Nat) (o : PeerStream.Outcome) (conn : Nat) (q : Span)
    (nodes : List Nat) (data : Bytes) : Result :=
  if accepted o conn q then
    let m := credited o conn q
    let req := clipped m o.offset q
    if req.start < req.stop then
      let out := SegmentAdd.reference req nodes (bounded n m) (bounded len data)
      ⟨out.arena,out.error,o.offset⟩
    else ⟨m,0,o.offset⟩
  else ⟨o.arena,transport o conn q,o.offset⟩

def reference (n len : Nat) (l : PeerStream.Layout) (m : Bytes) (xs : List Nat)
    (id : Varint) (q : Span) (nodes : List Nat) (data : Bytes) : Result :=
  if q.stop < StreamRead.streamLimit then
    receive n len (PeerStream.reference l m xs id) l.base.conn q nodes data
  else ⟨m,3,0⟩

def status : BitVec 64 := 0

end Quic.OnStreamFrame
