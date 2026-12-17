import Proofs.QuicConnFreeARM64ChildRoom
import Proofs.QuicConnFreeARM64Table
import Proofs.QuicConnFreeARM64Fetch
import Proofs.QuicConnFreeARM64Bound
import Proofs.QuicStreamAdvanceARM64Memory
import Proofs.QuicConnFreeFence

namespace Quic.ConnFree.ARM64

open Arm64
open Quic.Baseline Quic.ConnFree.Registered
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

variable {m : Bytes} {off i : Nat}
open Quic.StreamFree (shape)
open Quic.HeapAlloc (Heap)

def childBuffers (a : Invocation os) (s : State) : StreamFree.Registered.Buffers :=
  ⟨a.calls.stream.actualEntry, a.calls.nested.send.actualEntry, a.calls.nested.conn.actualEntry,
   a.calls.nested.index.actualEntry, a.calls.nested.slot.actualEntry, reg s 0, reg s 1, s.sp, reg s 30, a.extent⟩

def invoked (a : Invocation os) (s : State)
    (input : StreamFree.Registered.Resources (bytes s.mem) (childBuffers a s)) : Quic.StreamFree.ARM64.Invocation os :=
  ⟨s,a.calls.stream,a.calls.nested,a.extent,input⟩

structure ChildStart (a : Invocation os) (m : Bytes) (s : State) : Prop extends Held a m s where
  pc : s.pc = a.calls.stream.actualEntry
  arg0 : reg s 0 = (buffers a).state
  arg1 : reg s 1 = outputCell (buffers a)
  stack : s.sp = (streamArgs (buffers a)).sp
  link : reg s 30 = (streamArgs (buffers a)).ret

theorem ChildStart.args (e : Loaded load a) (h : ChildStart a m s) :
    childBuffers a s = streamArgs (buffers a) := by
  unfold childBuffers
  rw [e.link.sameSlot,h.arg0,h.arg1,h.link,h.stack]
  rfl

theorem ChildStart.resources {item : Member} {ss : List Member}
    {heap : Heap m (buffers a).extent} (e : Loaded load a) (h : ChildStart a m s)
    (input : StreamFree.Input (focus a.input.layout item ss) heap item.tx item.rx)
    (off : readLE (bytes s.mem) (outputCell (buffers a)).toNat 8 = a.input.layout.base.slot item.index) :
    ∃ res : StreamFree.Registered.Resources (bytes s.mem) (childBuffers a s),
      res.layout = focus a.input.layout item ss ∧ res.tx = item.tx ∧ res.rx = item.rx ∧
      shape res.heap = shape heap ∧
      ∀ i < (buffers a).extent, Quic.StreamFree.ARM64.original (invoked a s res) i = m i := by
  have view : ∀ i < (buffers a).extent,
      StreamFree.Registered.stateBytes (bytes s.mem) (childBuffers a s) i = m i := by
    rw [h.args e]
    exact h.view
  have pos : StreamFree.Registered.offsetWord (bytes s.mem) (childBuffers a s) =
      (focus a.input.layout item ss).stream := by rw [h.args e]; exact off
  exact ⟨⟨StreamDropRx.viewHeap heap view,_,_,_,pos,child_input input view⟩,
    rfl,rfl,rfl,rfl,view⟩

end Quic.ConnFree.ARM64
