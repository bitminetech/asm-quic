import Proofs.QuicConnFreeARM64ChildStart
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

theorem ChildStart.attach (e : Loaded load a) (h : ChildStart a m s)
    (input : StreamFree.Registered.Resources (bytes s.mem) (childBuffers a s)) :
    Attached a (invoked a s input) := by
  have eq : Quic.StreamFree.ARM64.buffers (invoked a s input) = streamArgs (buffers a) := h.args e
  have inc := includes (buffers a) os e.geometry
  have sz := sizes os (buffers a)
  have entry : (buffers a).entry = load.actualEntry := congrArg (·.actualEntry) e.caller
  have incoming := @child_binding os.profile (buffers a) (streamArgs (buffers a))
    load a.calls _ (fun v n => s.mem.canExec v n = true) e.geometry e.link e.incoming.1 entry (wrapper_bytes e h.frame)
    (fun v n hit => (MemoryFrame.executable h.frame _ _).trans (e.executable v n hit)) inc
  have ret := child_return e
  refine ⟨eq,rfl,rfl,?_⟩
  refine ⟨rfl,h.pc,h.live,e.link.nested,by rw [eq]; exact incoming,h.link.trans ret,
    ?_,?_,?_,?_,?_,?_,by rw [eq]; exact (child_stack e).2,
    by change s.sp.toNat % 16 = 0; rw [h.stack]; exact (child_stack e).1,?_,?_⟩
  · simp only [invoked]
    intro i
    obtain ⟨aligned,exec,word⟩ := e.streamImage i
    refine ⟨aligned,(MemoryFrame.executable h.frame _ _).trans exec,?_⟩
    rw [MemoryFrame.read32 h.frame]
    · exact word
    intro j hj
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    apply e.geometry.text .stream
    rw [sz.stream]
    have limit : i.val < 74 := i.isLt
    omega
  · apply MemoryFrame.callee h.frame e.calleeImage
    intro i hi
    exact e.geometry.text .heap (n := i) (by rw [sz.heap]; exact hi)
  · simp only [invoked]
    intro i
    obtain ⟨aligned,exec,word⟩ := e.connImage i
    refine ⟨aligned,(MemoryFrame.executable h.frame _ _).trans exec,?_⟩
    rw [MemoryFrame.read32 h.frame]
    · exact word
    intro j hj
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    apply e.geometry.text .conn
    rw [sz.conn]
    have limit : i.val < 8 := i.isLt
    omega
  · simp only [invoked]
    intro i
    obtain ⟨aligned,exec,word⟩ := e.indexImage i
    refine ⟨aligned,(MemoryFrame.executable h.frame _ _).trans exec,?_⟩
    rw [MemoryFrame.read32 h.frame]
    · exact word
    intro j hj
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    apply e.geometry.text .index
    rw [sz.index]
    have limit : i.val < 10 := i.isLt
    omega
  · simp only [invoked,e.link.sameSlot]
    intro i
    obtain ⟨aligned,exec,word⟩ := e.slotImage i
    refine ⟨aligned,(MemoryFrame.executable h.frame _ _).trans exec,?_⟩
    rw [MemoryFrame.read32 h.frame]
    · exact word
    intro j hj
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    apply e.geometry.text .slot
    rw [sz.slot]
    have limit : i.val < 8 := i.isLt
    omega
  · rw [eq]
    exact fun v n hit => (MemoryFrame.executable h.frame _ _).trans (e.streamExecutable v n hit)
  · rw [eq]
    intro v n hit
    apply Framed.read e h.frame
    rcases hit with state | arg | stack
    · exact .inl state
    · exact .inr (.inr (subinside inc.arg arg))
    · exact .inr (.inr (subinside inc.stackRead stack))
  · rw [eq]
    intro v n hit
    apply Framed.write e h.frame
    exact hit.elim Or.inl (fun stack => .inr (subinside inc.stackWrite stack))

end Quic.ConnFree.ARM64
