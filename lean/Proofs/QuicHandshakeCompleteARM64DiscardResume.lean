import Proofs.QuicHandshakeCompleteARM64ChildFrame
import Proofs.QuicHandshakeCompleteARM64DiscardRun

namespace Quic.HandshakeComplete.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.HandshakeComplete.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false


variable {os : OS} {a : Invocation os} {l : Load os.profile} {d : Children l} {s t : State}

variable {i : ActualInput a d s}

theorem DiscardArgs.resume (h : DiscardArgs a s) (e : Loaded l a)
    (r : DiscardSpace.Machine.ARM64.Returned (discardCall a d s i) t) :
    Control a t ∧ AtSite a t (resumeOffset .discard) := by
  have layout : DiscardSpace.Machine.ARM64.buffers (discardCall a d s i) = discardBuffers (buffers a) d :=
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
    change t.pc = (continuation (d.load .discard)) at pc
    rw [continuation_eq (bound_calls e d)] at pc
    exact pc
  refine ⟨⟨r.live,r.sp.trans h.sp,⟨r.vec.trans h.fixed.1,?_⟩,spills,writes⟩,back⟩
  intro j hi n19 n20 n21 n22 n23 n24 n29 n30
  exact (r.regs j hi).trans (h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n29 n30)

end Quic.HandshakeComplete.Machine.ARM64
