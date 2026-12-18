import Reference.QuicSlot
import Reference.QuicStreamRead
import Reference.QuicStreamResetLocal

namespace Quic.OnStreamWrite

open Quic.HeapAlloc

/-- The checked STREAM_WRITE event and the independently bounded arena.
    The two chains describe the selected stream's ownership, if live. -/
structure Input where
  extent : Nat
  eventSize : Nat
  event : Bytes
  arena : Bytes
  tx : List Nat
  rx : List Nat

namespace Input

def handle (x : Input) := BitVec.ofNat 64 (readLE x.event 16 8)
def count (x : Input) := readLE x.event 24 8
def table (x : Input) := BitVec.ofNat 64 (readLE x.arena 928 8)
def streams (x : Input) := BitVec.ofNat 64 (readLE x.arena 936 8)
def header (x : Input) (off : Slot.Word) : Slot.Header :=
  ⟨BitVec.ofNat 32 (readLE x.arena off.toNat 4),
    BitVec.ofNat 32 (readLE x.arena (off.toNat + 4) 4)⟩
def offset (x : Input) := Slot.result x.table x.streams 352 x.handle x.header
def slot (x : Input) := x.offset.toNat
def flags (x : Input) := StreamResetLocal.flags x.arena x.slot
def tail (x : Input) := readLE x.arena (StreamDrop.tailField x.slot) 8
def base (x : Input) := readLE x.arena (x.slot + 88) 8
def written (x : Input) := readLE x.arena (x.slot + 96) 8
def limit (x : Input) := readLE x.arena 144 8

def Ignored (x : Input) : Prop :=
  x.offset = 0 ∨ x.flags.getLsbD 4 ∨ x.flags.getLsbD 11 ∨ x.count = 0
instance (x : Input) : Decidable x.Ignored := by unfold Ignored; infer_instance

def Fits (x : Input) : Prop :=
  x.written + x.count < StreamRead.streamLimit ∧ x.written - x.base + x.count ≤ x.limit
instance (x : Input) : Decidable x.Fits := by unfold Fits; infer_instance

/-- RFC 9000 §19.8 bounds the final offset independently of the configured
    queue limit. Stream IDs, the LEN bit and FIN do not change that bound. -/
theorem fits_iff (x : Input) (id off : EthLib.Networking.Quic.Varint)
    (len fin : Bool) (data : ByteArray) (ho : off.val = x.written) (hn : data.size = x.count) :
    x.Fits ↔ (EthLib.Networking.Quic.Frame.Frame.stream id (some off) len fin data).Valid ∧
      x.written - x.base + x.count ≤ x.limit := by
  rw [StreamRead.ethlibStreamSpan, ho, hn]
  rfl

def allocation (x : Input) := HeapAlloc.result x.arena (16 + x.count)
def chunk (x : Input) := x.allocation.payload

def initialized (x : Input) : Bytes :=
  (Write.mk (x.chunk + 8) 8 x.count).apply
    ((Write.mk x.chunk 8 0).apply (x.allocation.after x.arena))

def copied (x : Input) : Bytes := fun i =>
  if x.chunk + 16 ≤ i ∧ i < x.chunk + 16 + x.count then
    x.event (32 + (i - (x.chunk + 16)))
  else x.initialized i

/-- Append to a nonempty chain through the old tail. For the first chunk,
    the stream offset of its first byte is the old written offset. -/
def linked (x : Input) : Bytes :=
  if x.tail = 0 then
    (Write.mk (x.slot + 88) 8 x.written).apply
      ((Write.mk (StreamDrop.headField x.slot) 8 x.chunk).apply x.copied)
  else (Write.mk x.tail 8 x.chunk).apply x.copied

def queued (x : Input) : Bytes :=
  (Write.mk (x.slot + 96) 8 (x.written + x.count)).apply
    ((Write.mk (StreamDrop.tailField x.slot) 8 x.chunk).apply x.linked)

/-- StreamWriteEvent in docs/reference/node.md and the queue fields in
    include/state.inc. A failed allocation cannot consume any heap space.
    Both rejection paths reset the original stream with application code 0. -/
def Result (x : Input) (after : Bytes) : Prop :=
  if x.Ignored then after = x.arena
  else if x.Fits ∧ x.chunk ≠ 0 then after = x.queued
  else StreamResetLocal.Result x.extent x.slot 0 x.arena x.tx x.rx after

end Input

def status : Slot.Word := 0

end Quic.OnStreamWrite
