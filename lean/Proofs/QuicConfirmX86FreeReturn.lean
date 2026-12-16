import Expected.QuicConfirmX86FreeEnv
import Proofs.QuicConfirmFreeLink
import Proofs.QuicDiscardSpaceRelease
import Proofs.QuicHeapFreeX86
import Proofs.QuicConfirmX86FreeOutput
import Proofs.QuicConfirmGeometry

namespace Quic.Confirm.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.Confirm.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapFree.X86_64 (ambient)



variable {d : Children l}
open Quic.HeapAlloc (Heap readLE)
open Quic.DiscardSpace.Registered (ValidPayload)
variable {es : List Event} {heap : Heap (arena a s) (buffers a).extent}

variable {h : FreeStart a s}

structure FreeReturn (a : Invocation os) (t : Cpu) : Prop extends Control a t where
  pc : t.rip = linkPC (buffers a) Site.tls
  status : t.regs.rax = 0
  connPtr : t.regs.rbx = connection a

theorem FreeEffect.resumed (w : FreeEffect d h heap t) (e : Loaded l a) :
    FreeReturn a t := by
  have wr := w.frame e
  have saved := h.saved.stateWrite e.geometry wr
  have writes := h.writes.trans (wr.weaken fun _ => Or.inl)
  have pc := continuation_eq (bound_calls e d) Site.tls

  have sp : t.regs.rsp = Quic.Confirm.Machine.X86_64.frame (buffers a) := by rw [w.sp,h.sp,BitVec.sub_add_cancel]
  refine ⟨⟨w.live,sp,⟨w.env.trans h.fixed.1,(w.regs .r12 (by simp [HeapFree.X86_64.preserved])).trans h.fixed.2.1,(w.regs .r13 (by simp [HeapFree.X86_64.preserved])).trans h.fixed.2.2.1,(w.regs .r14 (by simp [HeapFree.X86_64.preserved])).trans h.fixed.2.2.2.1,(w.regs .r15 (by simp [HeapFree.X86_64.preserved])).trans h.fixed.2.2.2.2⟩,saved,writes⟩,w.run.2.trans pc,w.status,?_⟩
  · exact (w.regs .rbx (by simp [HeapFree.X86_64.preserved])).trans h.connPtr

end Quic.Confirm.Machine.X86_64
