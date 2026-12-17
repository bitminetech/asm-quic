import Proofs.QuicConnFreeRISCV64ChildRoom
import Proofs.QuicConnFreeRISCV64Table
import Expected.QuicConnFreeRISCV64Complete
import Proofs.QuicHeapFreeRISCV64
import Proofs.RISCV64Resident
import Proofs.QuicConnFreeRISCV64Fetch

noncomputable section
namespace Quic.ConnFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.ConnFree.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}
variable {m : Bytes} {off i : Nat}
open Quic.StreamFree (shape)
open Quic.HeapAlloc (Heap)

def childBuffers (a : Invocation) (s : RAMMachine) : StreamFree.Registered.Buffers :=
  ⟨a.calls.stream.actualEntry, a.calls.nested.send.actualEntry, a.calls.nested.conn.actualEntry,
   a.calls.nested.index.actualEntry, a.calls.nested.slot.actualEntry, reg s .x10, reg s .x11, reg s .x2, reg s .x1, a.extent⟩

def invoked (a : Invocation) (s : RAMMachine)
    (input : StreamFree.Registered.Resources (bytes a s) (childBuffers a s)) : Quic.StreamFree.RISCV64.Invocation :=
  ⟨s,a.calls.stream,a.calls.nested,a.extent,a.physical,a.footprint,input⟩

structure ChildStart (a : Invocation) (m : Bytes) (s : RAMMachine) : Prop extends Held a m s where
  pc : s.regs.get? .PC = some a.calls.stream.actualEntry
  arg0 : s.regs.get? .x10 = some ((buffers a).state)
  arg1 : s.regs.get? .x11 = some (outputCell (buffers a))
  stack : s.regs.get? .x2 = some ((streamArgs (buffers a)).sp)
  link : s.regs.get? .x1 = some ((streamArgs (buffers a)).ret)
  remaining : ∀ r ∈ [.x18,.x19,.x20], (s.regs.get? r).isSome

theorem ChildStart.registers (e : Loaded load a) (h : ChildStart a m s) :
    ∀ r ∈ [.x2,.x8,.x9,.x10,.x11,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27],
      (s.regs.get? r).isSome := by
  intro r mem
  by_cases tmp : r ∈ [.x18,.x19,.x20]
  · exact h.remaining _ tmp
  by_cases saved : ¬ duringCall r
  · rw [← h.frame.1.regs r saved]
    exact e.registers r mem
  have state : s.regs.get? .x25 = some (buffers a).state := h.state
  have conn : s.regs.get? .x9 = some (ptr (buffers a) a.input.layout.conn) := h.conn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (try simp [h.stack,h.arg0,h.arg1,state,conn]) <;>
    simp [duringCall,volatileReg,ScratchRegister] at saved tmp

theorem ChildStart.args (e : Loaded load a) (h : ChildStart a m s) :
    childBuffers a s = streamArgs (buffers a) := by
  unfold childBuffers
  rw [e.link.sameSlot,
    show reg s .x10 = (buffers a).state by simp [reg,h.arg0],
    show reg s .x11 = outputCell (buffers a) by simp [reg,h.arg1],
    show reg s .x2 = (streamArgs (buffers a)).sp by simp [reg,h.stack],
    show reg s .x1 = (streamArgs (buffers a)).ret by simp [reg,h.link]]
  rfl

theorem ChildStart.resources {item : Member} {ss : List Member}
    {heap : Heap m (buffers a).extent} (e : Loaded load a) (h : ChildStart a m s)
    (input : StreamFree.Input (focus a.input.layout item ss) heap item.tx item.rx)
    (off : readLE (bytes a s) (outputCell (buffers a)).toNat 8 = a.input.layout.base.slot item.index) :
    ∃ res : StreamFree.Registered.Resources (bytes a s) (childBuffers a s),
      res.layout = focus a.input.layout item ss ∧ res.tx = item.tx ∧ res.rx = item.rx ∧
      shape res.heap = shape heap ∧
      ∀ i < (buffers a).extent, Quic.StreamFree.RISCV64.original (invoked a s res) i = m i := by
  have view : ∀ i < (buffers a).extent,
      StreamFree.Registered.stateBytes (bytes a s) (childBuffers a s) i = m i := by
    rw [h.args e]
    exact h.view
  have pos : StreamFree.Registered.offsetWord (bytes a s) (childBuffers a s) =
      (focus a.input.layout item ss).stream := by rw [h.args e]; exact off
  exact ⟨⟨StreamDropRx.viewHeap heap view,_,_,_,pos,child_input input view⟩,
    rfl,rfl,rfl,rfl,view⟩

end Quic.ConnFree.RISCV64
