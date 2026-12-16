import Expected.QuicDiscardSpaceRISCV64FreeRun
import Expected.QuicDiscardSpaceRISCV64FreeEnv
import Proofs.QuicDiscardSpaceFreeLink
import Proofs.QuicDiscardSpaceRelease
import Proofs.QuicHeapFreeRISCV64
import Proofs.QuicDiscardSpaceRISCV64FreeAdmit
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

def FreeStart.trace (h : FreeStart a k s) (d : Children l)
    (heap : Heap (arena a s) (buffers a).extent) :=
  HeapFree.RISCV64.traceFor (m := HeapFree.RISCV64.bytes (h.invocation heap) s)
    (HeapFree.RISCV64.buffers (d.load k.site).actualEntry (h.invocation heap)) (h.invocation heap).heap

structure FreeEffect (d : Children l) (h : FreeStart a k s)
    (heap : Heap (arena a s) (buffers a).extent) (t : RAMMachine) : Prop where
  run : FreeRun d k s (h.trace d heap) t
  scope : HeapFree.RISCV64.Scoped
    (HeapFree.RISCV64.buffers (d.load k.site).actualEntry (h.invocation heap)) (h.trace d heap)
  bound : (h.trace d heap).length ≤ 2400
  memory : bytes a t = HeapFree.Registered.outputBytes (bytes a s)
    (HeapFree.RISCV64.buffers (d.load k.site).actualEntry (h.invocation heap)) (h.invocation heap).heap
  sp : t.regs.get? .x2 = s.regs.get? .x2
  keeps : ResidentFrame a.footprint s t
  status : reg t .x10 = 0

theorem FreeStart.total (h : FreeStart a k s) (e : Loaded l a) (z : FreeEnv a d)
    (valid : ValidPayload heap (freePayload a s)) : ∃ t, FreeEffect d h heap t := by
  have entry := h.admit e z heap valid

  obtain ⟨t,w⟩ := HeapFree.RISCV64.witness entry
  have f : ResidentFrame a.footprint s t := w.abi.2.2
  exact ⟨t,⟨w.run.2,w.scope,w.bound,w.bytes,(f.1 .x2 (by unfold ScratchRegister;decide)).symm,
    f,w.status⟩⟩

theorem FreeEffect.unique (h : FreeStart a k s) (e : Loaded l a) (z : FreeEnv a d)
    (valid : ValidPayload heap (freePayload a s)) (w : FreeEffect d h heap t)
    {u : RAMMachine} (path : FreeRun d k s es u) : es = h.trace d heap ∧ u = t := by
  have entry := h.admit e z heap valid
  apply HeapFree.RISCV64.first_return_unique path.1 w.run.1 (path.2.trans w.run.2.symm)
  exact fun _ site eq => HeapFree.RISCV64.return_outside entry site (Option.some.inj (path.2.symm.trans eq))

end Quic.DiscardSpace.Machine.RISCV64
