import Expected.QuicDiscardSpaceARM64FreeEnv
import Proofs.QuicDiscardSpaceFreeLink
import Proofs.QuicDiscardSpaceRelease
import Proofs.QuicHeapFreeARM64
import Proofs.QuicDiscardSpaceARM64FreeOutput
import Proofs.QuicDiscardSpaceGeometry

namespace Quic.DiscardSpace.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}



variable {d : Children l} {k : BufferKind}
open Quic.HeapAlloc (Heap readLE)
variable {es : List Event} {heap : Heap (arena a s) (buffers a).extent}

variable {h : FreeStart a k s}

structure FreeReturn (a : Invocation os) (k : BufferKind) (t : State) : Prop extends Control a t where
  pc : t.pc = linkPC (buffers a) k.site
  status : reg t 0 = 0
  base : reg t 27 = (buffers a).state
  connPtr : HeapFree.ARM64.reg t 19 = connection a
  ptr : reg t 21 = pn a

theorem FreeEffect.resumed (w : FreeEffect d h heap t) (e : Loaded l a) (z : FreeEnv a d) :
    FreeReturn a k t := by
  have wr := w.frame e z
  have saved := h.saved.stateWrite e.geometry wr
  have writes := h.writes.trans (wr.weaken fun _ => Or.inl)
  have pc := continuation_eq (bound_calls e d) k.site

  have fixed : Fixed a t := by
    refine ⟨w.vec.trans h.fixed.1,?_⟩
    intro i hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    exact (w.regs i hi).trans (h.fixed.2 i hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30)
  refine ⟨⟨w.live,w.sp.trans h.sp,fixed,saved,writes⟩,w.run.2.trans pc,w.status,?_,?_,?_⟩
  · exact (w.regs 27 (by decide)).trans h.base
  · exact (w.regs 19 (by decide)).trans h.connPtr
  · exact (w.regs 21 (by decide)).trans h.ptr

end Quic.DiscardSpace.Machine.ARM64
