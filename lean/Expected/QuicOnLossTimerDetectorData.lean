import Expected.QuicOnLossTimerPost
import Expected.QuicDetectLossStorage

namespace Quic.OnLossTimer.Registered
open Quic.Baseline (Address)
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.SetLossTimer (Space)
open Quic.RecordGone (Inside Same)
open Quic.RangesAdd (readWord)
open Quic.DetectLoss.Registered (Ring Snapshot Handler Progress)
open Quic.DetectLoss (retireSlot)

def detector (p : Profile) (b : Buffers) : DetectLoss.Registered.Buffers :=
  ⟨b.child .detect,b.state,b.work p,b.childSP p,b.entry + BitVec.ofNat 64 (((callSite p 1).edge.site - (linkMap p).entry).toNat + p.callLength),b.extent⟩

def nodeData (b : Buffers) (m : Bytes) : Bytes := fun i => m (b.state.toNat+i)

/-- A live connection owns an allocated ring even when its occupied prefix is empty.
    The trim operation reads all three metadata words in the empty case. -/
structure RingShape (b : Buffers) (r : Ring) (count : Nat) (m : Bytes) : Prop where
  base : (readWord m (b.conn+2192)).toNat = r.base
  capacity : (readWord m (b.conn+2200)).toNat = r.capacity
  head : (readWord m (b.conn+2208)).toNat = r.head
  countWord : (readWord m (b.conn+2216)).toNat = count
  limit : r.capacity ≤ RingTidy.maximumCapacity
  first : r.head < r.capacity
  fits : Inside b.extent r.base (128*r.capacity)
  later : b.conn + 2520 ≤ r.base
  bound : count ≤ r.capacity

structure DetectorData (p : Profile) (b : Buffers) (q : Space)
    (x : DetectLoss.Expected.Input) (r : Ring) (m : Bytes) where
  space : x.space = q.id.toNat
  header : Inside b.extent 0 928
  size : (readWord m 0).toNat = b.extent
  table : Inside b.extent (readWord m 912).toNat (2520*(readWord m 920).toNat)
  index : ∃ i < (readWord m 920).toNat, b.conn = (readWord m 912).toNat + 2520*i
  live : RecordGone.readLE m (b.conn+4) 4 = 1
  ring : RingShape b r x.occupied.length m
  data : Snapshot b.extent b.conn r m x
  heap : x.occupied ≠ [] →
    let heap := HeapAlloc.readLE m HeapAlloc.heapOffsetField 8
    heap ≤ r.base ∧ (0 < r.historyCapacity → heap ≤ r.historyBase)
  handler : ∀ {i u slot}, Progress b.extent b.conn x m i u →
    x.occupied[i]? = some slot → retireSlot x slot = true → Handler (detector p b) b.conn slot u

/-- State grants depend only on bytes of the arena. Bytes outside it, including
    the stack words used to pass the two detector arguments, are unconstrained. -/
def LossInput (p : Profile) (b : Buffers) (q : Space) (x : DetectLoss.Expected.Input)
    (r : Ring) (initial : Bytes) :=
  ∀ m, Same b.extent m (nodeData b initial) → DetectorData p b q x r m

end Quic.OnLossTimer.Registered
