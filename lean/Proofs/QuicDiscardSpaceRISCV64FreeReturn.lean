import Expected.QuicDiscardSpaceRISCV64FreeEnv
import Proofs.QuicDiscardSpaceFreeLink
import Proofs.QuicDiscardSpaceRelease
import Proofs.QuicHeapFreeRISCV64
import Proofs.QuicDiscardSpaceRISCV64FreeOutput
import Proofs.QuicDiscardSpaceGeometry

noncomputable section
namespace Quic.DiscardSpace.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}



variable {d : Children l} {k : BufferKind}
open Quic.HeapAlloc (Heap readLE)
variable {es : List Event} {heap : Heap (arena a s) (buffers a).extent}

variable {h : FreeStart a k s}

structure FreeReturn (a : Invocation) (k : BufferKind) (t : RAMMachine) : Prop extends Control a t where
  pc : t.regs.get? .PC = some (linkPC (buffers a) k.site)
  status : reg t .x10 = 0
  base : HasWord t 25 (buffers a).state
  connPtr : HasWord t 9 (connection a)
  ptr : HasWord t 19 (pn a)
  timerRegs : TimerRegs t

theorem FreeEffect.resumed (w : FreeEffect d h heap t) (e : Loaded l a) :
    FreeReturn a k t := by
  have wr := w.frame e
  have saved := h.saved.stateWrite e.geometry wr
  have writes := h.writes.trans (wr.weaken fun _ => Or.inl)
  have pc := continuation_eq (bound_calls e d) k.site

  have fixed : CallFrame a s := h.fixed
  refine ⟨⟨?_,fixed.trans w.keeps,saved,writes⟩,w.run.2.trans (congrArg some pc),w.status,?_,?_,?_,?_⟩
  · exact w.sp.trans h.sp
  · exact (w.keeps.1 .x25 (by unfold ScratchRegister;decide)).symm.trans h.base
  · exact (w.keeps.1 .x9 (by unfold ScratchRegister;decide)).symm.trans h.connPtr
  · exact (w.keeps.1 .x19 (by unfold ScratchRegister;decide)).symm.trans h.ptr
  · obtain ⟨x,y,hx,hy⟩ := h.timerRegs
    exact ⟨x,y,(w.keeps.1 .x18 (by unfold ScratchRegister;decide)).symm.trans hx,
      (w.keeps.1 .x20 (by unfold ScratchRegister;decide)).symm.trans hy⟩

end Quic.DiscardSpace.Machine.RISCV64
