import Expected.QuicCryptoOutRegions

namespace Quic.CryptoOut
open Quic.Baseline
open Quic.HeapAlloc (Bytes Heap readLE)

structure Input where
  arena : Bytes
  msg : Bytes
  size : Nat
  extent : Nat
  request : Request

def Input.used (x : Input) := readLE x.arena x.request.transcript 8
def Input.payload (x : Input) := readLE x.arena x.request.slot 8
def Input.queued (x : Input) := if x.payload = 0 then 0 else readLE x.arena (x.request.slot + 8) 8
def Input.answer (x : Input) := reference x.arena x.msg x.request

structure Valid (x : Input) where
  heap : Heap x.arena x.size
  layout : Layout heap x.request
  fits : x.request.count ≤ x.extent

/-- No message bytes, transcript bytes, or other connection contents are controls. -/
structure Public (x y : Input) : Prop where
  request : x.request = y.request
  used : x.used = y.used
  payload : x.payload = y.payload
  queued : x.queued = y.queued
  allocator : ∃ v : Valid x, ∃ w : Valid y,
    v.heap.start = w.heap.start ∧ v.heap.top = w.heap.top ∧ v.heap.freeList = w.heap.freeList

namespace Registered
structure Agrees (b : Buffers) (mem : Bytes) (x : Input) : Prop where
  valid : Nonempty (Valid x)
  extent : b.extent = x.size
  size : b.msgSize = x.extent
  state : ∀ i < b.extent, view mem b.state i = x.arena i
  source : ∀ i < b.msgSize, view mem b.msg i = x.msg i
  slot : readLE (view mem b.args) 0 8 = x.request.slot
  transcript : readLE (view mem b.args) 8 8 = x.request.transcript
  count : readLE (view mem b.args) 16 8 = x.request.count

end Registered
end Quic.CryptoOut
