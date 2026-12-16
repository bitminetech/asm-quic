import Expected.QuicDiscardSpaceX86FreeEnv
import Proofs.QuicDiscardSpaceFreeLink
import Proofs.QuicDiscardSpaceRelease
import Proofs.QuicHeapFreeX86
import Proofs.QuicDiscardSpaceX86FreeOutput
import Proofs.QuicDiscardSpaceGeometry

namespace Quic.DiscardSpace.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapFree.X86_64 (ambient)



variable {d : Children l} {k : BufferKind}
open Quic.HeapAlloc (Heap readLE)
variable {es : List Event} {heap : Heap (arena a s) (buffers a).extent}

variable {h : FreeStart a k s}

structure FreeReturn (a : Invocation os) (k : BufferKind) (t : Cpu) : Prop extends Control a t where
  pc : t.rip = linkPC (buffers a) k.site
  status : t.regs.rax = 0
  base : t.regs.r15 = (buffers a).state
  connPtr : t.regs.rbx = connection a
  ptr : t.regs.r12 = pn a

theorem FreeEffect.resumed (w : FreeEffect d h heap t) (e : Loaded l a) :
    FreeReturn a k t := by
  have wr := w.frame e
  have saved := h.saved.stateWrite e.geometry wr
  have writes := h.writes.trans (wr.weaken fun _ => Or.inl)
  have pc := continuation_eq (bound_calls e d) k.site

  have sp : t.regs.rsp = Quic.DiscardSpace.Machine.X86_64.frame (buffers a) := by rw [w.sp,h.sp,BitVec.sub_add_cancel]
  refine ⟨⟨w.live,sp,w.env.trans h.fixed,saved,writes⟩,w.run.2.trans pc,w.status,?_,?_,?_⟩
  · exact (w.regs .r15 (by simp [HeapFree.X86_64.preserved])).trans h.base
  · exact (w.regs .rbx (by simp [HeapFree.X86_64.preserved])).trans h.connPtr
  · exact (w.regs .r12 (by simp [HeapFree.X86_64.preserved])).trans h.ptr

end Quic.DiscardSpace.Machine.X86_64
