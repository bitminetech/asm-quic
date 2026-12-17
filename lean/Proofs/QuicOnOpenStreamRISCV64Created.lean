import Proofs.QuicOnOpenStreamRISCV64Create
import Proofs.QuicOnOpenStreamCreated

noncomputable section
namespace Quic.OnOpenStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

variable {es : List Event}

def createTrace (b : Buffers) (x : Input) :=
  Quic.StreamNew.RISCV64.trace (creationKey .linuxRV b x)

theorem child_run (e : Loaded load a) (k : CreationReady a s) (active : a.x.Active) :
    ∃ t, StreamNew.Registered.Completed Quic.StreamNew.RISCV64.machine.model a.calls.create (child e k active)
      (createTrace a.b a.x) t := by
  obtain ⟨t,w⟩ := Quic.StreamNew.RISCV64.run_complete (create_loaded e k active)
  have data := k.held.view.transfer e.geometry e.input
  have key := child_key data k.staged active (child e k active).input
    (child_buffers e k active) (child_layout e k active)
  unfold createTrace
  rw [← key]
  exact ⟨t,w⟩

theorem child_route (e : Loaded load a) (k : CreationReady a s) (active : a.x.Active)
    (w : StreamNew.Registered.Completed Quic.StreamNew.RISCV64.machine.model a.calls.create (child e k active) es t) :
    Route engine .linuxRV a.b (children a) [.create es] s t ∧
    es.length ≤ StreamNew.Registered.fuel a.x.layout := by
  refine ⟨creation_route k.pc ⟨child e k active,rfl,rfl,child_buffers e k active,
    rfl,create_loaded e k active,w.ran⟩,?_⟩
  rw [← child_layout e k active];exact w.bound

theorem child_frame (e : Loaded load a) (k : CreationReady a s) (active : a.x.Active)
    (w : StreamNew.Registered.Completed Quic.StreamNew.RISCV64.machine.model a.calls.create (child e k active) es t) :
    AfterCall .linuxRV a.b (bytes a s) (bytes a t) := by
  intro v h
  apply w.preserve v
  change StreamNew.Registered.untouched _ (Quic.StreamNew.RISCV64.buffers (child e k active)) v
  rw [child_buffers]
  exact h

theorem child_spill (e : Loaded load a) (k : CreationReady a s)
    (h : AfterCall .linuxRV a.b (bytes a s) (bytes a t)) :
    Spill (saveBase a.b) (saved a) (bytes a t) := by
  intro j hj
  have pos := saved_position e j hj
  have cell := save_cell e j hj
  exact (h.word e.geometry cell (by unfold buffers;omega)).trans (k.held.spill j hj)

end Quic.OnOpenStream.RISCV64
