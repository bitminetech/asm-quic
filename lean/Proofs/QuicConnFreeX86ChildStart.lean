import Proofs.QuicConnFreeX86ChildRoom
import Proofs.QuicConnFreeX86Table
import Proofs.QuicConnFreeX86Fetch
import Proofs.QuicConnFreeX86Bound
import Proofs.QuicStreamAdvanceX86Memory
import Proofs.QuicConnFreeFence

namespace Quic.ConnFree.X86_64

open X86
open Quic.Baseline Quic.ConnFree.Registered
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

variable {m : Bytes} {off i : Nat}
open Quic.StreamFree (shape)
open Quic.HeapAlloc (Heap)

def childBuffers (a : Invocation os) (s : Cpu) : StreamFree.Registered.Buffers :=
  ⟨a.calls.stream.actualEntry, a.calls.nested.send.actualEntry, a.calls.nested.conn.actualEntry,
   a.calls.nested.index.actualEntry, a.calls.nested.slot.actualEntry, s.regs.rdi, s.regs.rsi, s.regs.rsp, s.mem.readSize .q s.regs.rsp, a.extent⟩

def invoked (a : Invocation os) (s : Cpu)
    (input : StreamFree.Registered.Resources (bytes s.mem) (childBuffers a s)) : Quic.StreamFree.X86_64.Invocation os :=
  ⟨s,a.calls.stream,a.calls.nested,a.extent,a.readable,a.writable,a.executable,input⟩

structure ChildStart (a : Invocation os) (m : Bytes) (s : Cpu) : Prop extends Held a m s where
  pc : s.rip = a.calls.stream.actualEntry
  arg0 : s.regs.rdi = (buffers a).state
  arg1 : s.regs.rsi = outputCell (buffers a)
  stack : s.regs.rsp = (streamArgs (buffers a)).sp
  link : s.mem.readSize .q s.regs.rsp = (streamArgs (buffers a)).ret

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
      ∀ i < (buffers a).extent, Quic.StreamFree.X86_64.original (invoked a s res) i = m i := by
  have view : ∀ i < (buffers a).extent,
      StreamFree.Registered.stateBytes (bytes s.mem) (childBuffers a s) i = m i := by
    rw [h.args e]
    exact h.view
  have pos : StreamFree.Registered.offsetWord (bytes s.mem) (childBuffers a s) =
      (focus a.input.layout item ss).stream := by rw [h.args e]; exact off
  exact ⟨⟨StreamDropRx.viewHeap heap view,_,_,_,pos,child_input input view⟩,
    rfl,rfl,rfl,rfl,view⟩

end Quic.ConnFree.X86_64
