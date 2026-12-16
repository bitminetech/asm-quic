import Expected.QuicConfirmRISCV64FreeEnv
import Proofs.QuicConfirmFreeLink
import Proofs.QuicDiscardSpaceRelease
import Proofs.QuicHeapFreeRISCV64
import Proofs.QuicConfirmRISCV64FreeOutput
import Proofs.QuicConfirmGeometry

noncomputable section
namespace Quic.Confirm.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.Confirm.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}



variable {d : Children l}
open Quic.HeapAlloc (Heap readLE)
open Quic.DiscardSpace.Registered (ValidPayload)
variable {es : List Event} {heap : Heap (arena a s) (buffers a).extent}

variable {h : FreeStart a s}

structure FreeReturn (a : Invocation) (t : RAMMachine) : Prop extends Control a t where
  pc : t.regs.get? .PC = some (linkPC (buffers a) Site.tls)
  status : reg t .x10 = 0
  connPtr : HasWord t 9 (connection a)

theorem FreeEffect.resumed (w : FreeEffect d h heap t) (e : Loaded l a) :
    FreeReturn a t := by
  have wr := w.frame e
  have saved := h.saved.stateWrite e.geometry wr
  have writes := h.writes.trans (wr.weaken fun _ => Or.inl)
  have pc := continuation_eq (bound_calls e d) Site.tls

  have fixed : CallFrame a s := h.fixed.1
  refine ⟨⟨?_,⟨fixed.trans w.keeps,(w.keeps.1 .x25 (by unfold ScratchRegister;decide)).symm.trans h.fixed.2.1,(w.keeps.1 .x26 (by unfold ScratchRegister;decide)).symm.trans h.fixed.2.2.1,(w.keeps.1 .x27 (by unfold ScratchRegister;decide)).symm.trans h.fixed.2.2.2⟩,saved,writes⟩,w.run.2.trans (congrArg some pc),w.status,?_⟩
  · exact w.sp.trans h.sp
  · exact (w.keeps.1 .x9 (by unfold ScratchRegister;decide)).symm.trans h.connPtr

end Quic.Confirm.Machine.RISCV64
