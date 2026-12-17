import Proofs.QuicConnFreeX86ChildStart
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

theorem ChildStart.attach (e : Loaded load a) (h : ChildStart a m s)
    (input : StreamFree.Registered.Resources (bytes s.mem) (childBuffers a s)) :
    Attached a (invoked a s input) := by
  have eq : Quic.StreamFree.X86_64.buffers (invoked a s input) = streamArgs (buffers a) := h.args e
  have inc := includes (buffers a) os e.geometry
  have sz := sizes os (buffers a)
  have entry : (buffers a).entry = load.actualEntry := congrArg (·.actualEntry) e.caller
  have incoming := @child_binding os.profile (buffers a) (streamArgs (buffers a))
    load a.calls _ (fun v n => ∀ i < n, a.executable (v + BitVec.ofNat 64 i)) e.geometry e.link e.incoming.1 entry (wrapper_bytes e h.frame)
    (fun v n hit i hi => (e.codeExecutable _ (Part.member .wrapper _ _) _
      (Quic.HeapAlloc.Registered.offset_in (e.geometry.codeValid _ (Part.member .wrapper _ _)) hit hi)).1) inc
  have ret := child_return e
  refine ⟨eq,rfl,rfl,rfl,rfl,rfl,?_⟩
  refine ⟨rfl,h.pc,h.live,e.link.nested,by rw [eq]; exact incoming,by rw [eq]; exact ret,
    ?_,?_,?_,?_,?_,by rw [eq]; exact (child_stack e).2,
    by change s.regs.rsp.toNat % 16 = 8; rw [h.stack]; exact (child_stack e).1,
    (congrArg Prod.fst h.ambient).trans e.directionClear,?_,?_,?_,?_⟩
  · intro i hi
    have lim : i < 296 := hi
    exact (h.frame _ (e.geometry.text .stream (n := i) (by rw [sz.stream]; exact lim))).trans
      (e.streamImage i hi)
  · intro i hi
    have lim : i < 208 := hi
    exact (h.frame _ (e.geometry.text .heap (n := i) (by rw [sz.heap]; exact lim))).trans
      (e.calleeImage i hi)
  · simp only [invoked]
    rw [← e.connImage]
    apply List.map_congr_left
    intro i hi
    have limit := List.mem_range.mp hi
    exact congrArg UInt8.ofBitVec (h.frame _ (e.geometry.text .conn (n := i)
      (by rw [sz.conn]; exact limit)))
  · simp only [invoked]
    rw [← e.indexImage]
    apply List.map_congr_left
    intro i hi
    have limit := List.mem_range.mp hi
    exact congrArg UInt8.ofBitVec (h.frame _ (e.geometry.text .index (n := i)
      (by rw [sz.index]; exact limit)))
  · simp only [invoked,e.link.sameSlot]
    rw [← e.slotImage]
    apply List.map_congr_left
    intro i hi
    have limit := List.mem_range.mp hi
    exact congrArg UInt8.ofBitVec (h.frame _ (e.geometry.text .slot (n := i)
      (by rw [sz.slot]; exact limit)))
  · rw [eq]
    exact fun r hr => e.codeExecutable _ (List.mem_cons_of_mem _ hr)
  · rw [← ret]
    exact (e.codeExecutable _ (Part.member .wrapper _ _) _ (child_back e)).2
  · rw [eq]
    intro v hit
    apply e.readable
    rcases hit with state | arg | stack
    · exact .inl state
    · exact .inr (.inr (submem inc.arg arg))
    · exact .inr (.inr (submem inc.stackRead stack))
  · rw [eq]
    intro v hit
    apply e.writable
    exact hit.elim Or.inl (fun stack => .inr (submem inc.stackWrite stack))

end Quic.ConnFree.X86_64
