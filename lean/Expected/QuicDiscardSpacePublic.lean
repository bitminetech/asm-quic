import Expected.QuicDiscardSpaceTopology
import Expected.QuicDiscardSpaceCost

namespace Quic.DiscardSpace.Registered
open Quic.Baseline (Address)
open Quic.HeapAlloc (Bytes)
open Quic.DropSpaceRecords (decode ring Request readWord)

def recordKey (b : DropSpaceRecords.Registered.Buffers) (m arg : Bytes) :=
  let q := decode arg
  (DropSpaceRecords.Registered.Input.mk b (mark m q) arg q (ring m q)).key

def timerState (m arg : Bytes) :=
  let q := decode arg
  clear (DropSpaceRecords.run (mark m q) arg).1 q

def publicSlots : List Nat :=
  [400,832,408,896,1328,904,1392,1824,1400,8,16,72,2272,2280,2096,2296,2352,2360,856]

structure TimerAgrees (q : Request) (m n : Bytes) : Prop where
  clock : readWord m 208 = readWord n 208
  fields : ∀ i ∈ publicSlots, readWord m (q.connection + i) = readWord n (q.connection + i)

/-- First-discard control depends on allocator topology and the two offsets,
    the retirement key, and the clock and recovery fields supplied to the
    timer after reference retirement and clearing. No payload, packet body,
    key material, allocator usage counter or scratch byte is classified public. -/
structure FirstAgrees {m n : Bytes} {p r : Buffers} (a : Input m p) (b : Input n r) : Prop where
  heap : topology a.heap = topology b.heap
  tx : send (stateBytes m p) (decode (requestBytes m p)) = send (stateBytes n r) (decode (requestBytes n r))
  rx : receive (stateBytes m p) (decode (requestBytes m p)) = receive (stateBytes n r) (decode (requestBytes n r))
  records : ∀ ptrs, recordKey ptrs (stateBytes m p) (requestBytes m p) =
    recordKey ptrs (stateBytes n r) (requestBytes n r)
  timer : TimerAgrees (decode (requestBytes m p)) (timerState (stateBytes m p) (requestBytes m p))
    (timerState (stateBytes n r) (requestBytes n r))

structure Agrees {m n : Bytes} {p r : Buffers} (a : Input m p) (b : Input n r) : Prop where
  buffers : p = r
  request : decode (requestBytes m p) = decode (requestBytes n r)
  flag : discarded (stateBytes m p) (decode (requestBytes m p)) =
    discarded (stateBytes n r) (decode (requestBytes n r))
  fresh : discarded (stateBytes m p) (decode (requestBytes m p)) = false → FirstAgrees a b

end Quic.DiscardSpace.Registered
