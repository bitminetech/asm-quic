import Proofs.QuicStreamAckedMovePublic

namespace Quic.StreamAcked.Registered

open Quic.HeapAlloc (Bytes Heap readLE)
open Quic.StreamAdvance
open Quic.StreamDropRx (viewHeap view_read viewSlot viewAfter)
open Quic.RangesRemove (count)
open Quic.RangesAdd (Interval readWord)

variable {p : Buffers} {s : Nat} {m u t : Bytes} {h : Heap m p.extent} {ps rs : List Nat}

open Quic.HeapFree (allocatedBlock)

variable {orig : Bytes} {a : Input orig p} {c : StreamAdvance.Registered.Buffers}

def Ownership {orig : Bytes} {p : Buffers} (a : Input orig p)
    (retired : List Nat) (t : Bytes) (n : Nat) : Prop :=
  ∃ updated : Heap t n, updated.start = a.heap.start ∧ updated.top = a.heap.top ∧
    ∀ off, (∃ b, allocatedBlock updated off = some b) ↔
      off ∉ retired ∧ ∃ b, allocatedBlock a.heap off = some b

def Advanced {orig : Bytes} {p : Buffers} (a : Input orig p) (t : Bytes) : Prop :=
  ∃ released final, released <+: a.offsets ∧
    StreamAdvance.Result p.extent (request orig p).stream (phase orig p).1 a.offsets released final ∧
    View p t final ∧ Ownership a released t p.extent

namespace ChildInput
variable {i : StreamAdvance.Registered.Input m c} (x : ChildInput a i)
include x

theorem block (off : Nat) : allocatedBlock i.heap off = allocatedBlock a.heap off := by
  unfold allocatedBlock
  rw [x.start,x.blocks]

set_option maxHeartbeats 750000 in
theorem result (out : Outcome i.heap (StreamAdvance.Registered.offsetWord m c) i.offsets t) :
    Advanced a t := by
  obtain ⟨rs,final,pr,res,same,h,lo,hi,owned⟩ := out.retired
  have endHeap : Ownership a rs t c.extent := by
    refine ⟨h,lo.trans x.start,hi.trans x.top,?_⟩
    intro off
    rw [owned,x.block]
  rw [x.extent] at endHeap same
  rw [x.offsets] at pr
  rw [x.offsets,x.same,x.extent,x.offset] at res
  obtain ⟨target,result,view⟩ := x.view.symm.advance a.slot_fit
    (chunks_fit (p := p) a.queue) a.stage.cap res
  exact ⟨rs,target,pr,result,View.trans same view,endHeap⟩

end ChildInput
end Quic.StreamAcked.Registered
