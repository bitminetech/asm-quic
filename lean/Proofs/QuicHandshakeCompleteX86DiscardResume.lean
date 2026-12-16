import Proofs.QuicHandshakeCompleteX86ChildFrame
import Proofs.QuicHandshakeCompleteX86DiscardRun

namespace Quic.HandshakeComplete.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.HandshakeComplete.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

open Quic.HeapFree.X86_64 (ambient)

variable {os : OS} {a : Invocation os} {l : Load os.profile} {d : Children l} {s t : Cpu}

variable {i : ActualInput a d s}

theorem DiscardArgs.resume (h : DiscardArgs a s) (e : Loaded l a)
    (r : DiscardSpace.Machine.X86_64.Returned (discardCall a d s i) t) :
    Control a t ∧ AtSite a t (resumeOffset .discard) := by
  have layout : DiscardSpace.Machine.X86_64.buffers (discardCall a d s i) = discardBuffers (buffers a) d :=
    h.layout e d
  have mem := r.writes
  rw [layout] at mem
  have child : MemoryFrame (childWrite os.profile (buffers a)) s.mem t.mem :=
    mem.weaken fun _ => discard_child e.geometry d
  have spills := h.saved.child e.geometry child
  have writes := h.writes.trans (child.weaken fun _ => child_mutable)
  have pc := r.pc
  rw [layout] at pc
  have back : AtSite a t (resumeOffset .discard) := by
    change t.rip = (continuation (d.load .discard)) at pc
    rw [continuation_eq (bound_calls e d)] at pc
    exact pc
  have sp : t.regs.rsp = frame (buffers a) := by
    change t.regs.rsp = _
    have ret : t.regs.rsp = s.regs.rsp + 8 := r.sp
    rw [ret,h.sp];bv_omega
  refine ⟨⟨r.live,sp,⟨r.other.trans h.fixed.1,?_,?_,?_,?_⟩,spills,writes⟩,back⟩
  · exact (r.regs .r12 (by simp [HeapFree.X86_64.preserved])).trans h.fixed.2.1
  · exact (r.regs .r13 (by simp [HeapFree.X86_64.preserved])).trans h.fixed.2.2.1
  · exact (r.regs .r14 (by simp [HeapFree.X86_64.preserved])).trans h.fixed.2.2.2.1
  · exact (r.regs .r15 (by simp [HeapFree.X86_64.preserved])).trans h.fixed.2.2.2.2

end Quic.HandshakeComplete.Machine.X86_64
