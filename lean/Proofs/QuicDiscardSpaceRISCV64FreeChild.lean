import Proofs.QuicDiscardSpaceRISCV64SetupRx
import Expected.QuicDiscardSpaceRISCV64FreeEnv
import Proofs.QuicDiscardSpaceFreeLink
import Proofs.QuicDiscardSpaceRelease
import Proofs.QuicHeapFreeRISCV64
import Proofs.QuicDiscardSpaceRISCV64SetupTx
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

def ReleaseRun (a : Invocation) (d : Children l) (k : BufferKind) (s u : RAMMachine)
    (shape : Topology) (payload : Nat) : Prop :=
  ∃ t, HandoffFree a k s t ∧ ∃ (h : FreeStart a k t)
    (heap : Heap (arena a t) (buffers a).extent),
    topology heap = shape ∧ freePayload a t = payload ∧
    ValidPayload heap (freePayload a t) ∧ FreeEffect d h heap u

theorem HandoffFree.release (setup : HandoffFree a k s t)
    (e : Loaded l a) (z : FreeEnv a d)
    (heap : Heap (arena a s) (buffers a).extent) {off : Nat}
    (valid : ValidPayload heap off)
    (read : DropSpaceRecords.readWord (arena a s)
      (DiscardSpace.space (req a) + k.field) = off) :
    ∃ u, ReleaseRun a d k s u (topology heap) off ∧ FreeReturn a k u ∧
      Same (buffers a).extent (arena a u) (HeapFree.after heap off) := by
  obtain ⟨steps,h,view,arg⟩ := setup
  have actual := arg.trans ((handle_value a k s).trans read)
  let next := StreamDropRx.viewHeap heap view
  have grant : ValidPayload next (freePayload a t) := by
    rw [actual]
    exact valid
  obtain ⟨u,w⟩ := h.total e z grant
  refine ⟨u,⟨t,⟨steps,h,view,arg⟩,h,next,rfl,actual,grant,w⟩,w.resumed e,?_⟩
  have effect := (w.effect e).1
  rw [actual] at effect
  exact fun i hi => (effect i hi).trans (StreamDropRx.viewAfter heap view off i hi)

end Quic.DiscardSpace.Machine.RISCV64
