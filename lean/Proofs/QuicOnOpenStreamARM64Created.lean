import Proofs.QuicOnOpenStreamARM64Create
import Proofs.QuicOnOpenStreamCreated

namespace Quic.OnOpenStream.ARM64

open Arm64
open Quic.Baseline Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

variable {es : List Event}

def createTrace (b : Buffers) (x : Input) (os : OS) :=
  Quic.StreamNew.ARM64.trace os (creationKey os.profile b x)

theorem child_run (e : Loaded load a) (k : CreationReady a s) (active : a.x.Active) :
    ∃ t, StreamNew.Registered.Completed (Quic.StreamNew.ARM64.machine os).model a.calls.create (child e k active)
      (createTrace a.b a.x os) t := by
  obtain ⟨t,w⟩ := Quic.StreamNew.ARM64.run_complete (create_loaded e k active)
  have data := k.held.view.transfer e.geometry e.input
  have key := child_key data k.staged active (child e k active).input
    (child_buffers e k active) (child_layout e k active)
  unfold createTrace
  rw [← key]
  exact ⟨t,w⟩

theorem child_route (e : Loaded load a) (k : CreationReady a s) (active : a.x.Active)
    (w : StreamNew.Registered.Completed (Quic.StreamNew.ARM64.machine os).model a.calls.create (child e k active) es t) :
    Route engine os.profile a.b (children a) [.create es] s t ∧
    es.length ≤ StreamNew.Registered.fuel a.x.layout := by
  refine ⟨creation_route (congrArg some k.pc) ⟨child e k active,rfl,rfl,child_buffers e k active,
    create_loaded e k active,w.ran⟩,?_⟩
  rw [← child_layout e k active];exact w.bound

theorem child_frame (e : Loaded load a) (k : CreationReady a s) (active : a.x.Active)
    (w : StreamNew.Registered.Completed (Quic.StreamNew.ARM64.machine os).model a.calls.create (child e k active) es t) :
    AfterCall os.profile a.b (bytes s.mem) (bytes t.mem) := by
  intro v h
  apply w.preserve v
  change StreamNew.Registered.untouched _ (Quic.StreamNew.ARM64.buffers (child e k active)) v
  rw [child_buffers]
  exact h

theorem child_spill (e : Loaded load a) (k : CreationReady a s)
    (h : AfterCall os.profile a.b (bytes s.mem) (bytes t.mem)) :
    Spill (saveBase a.b) (saved a) (bytes t.mem) := by
  intro j hj
  have pos := saved_position e j hj
  have cell := save_cell e j hj
  exact (h.word e.geometry cell (by unfold buffers;omega)).trans (k.held.spill j hj)

end Quic.OnOpenStream.ARM64
