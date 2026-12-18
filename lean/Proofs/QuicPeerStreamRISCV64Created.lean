import Expected.QuicPeerStreamRISCV64Children
import Proofs.QuicOnOpenStreamRISCV64Precise
import Proofs.QuicPeerStreamRISCV64Create

noncomputable section
namespace Quic.PeerStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

variable {m : Bytes} {i : Nat}

variable {es : List Event}

theorem coverage_checked : coverage :=
  ⟨lookupChecked, Quic.StreamNew.RISCV64.verified⟩

theorem creation_route {es} (pc : engine.pc s = some a.b.create)
    (w : creationWitness a s t es) :
    Route engine .linuxRV a.b (children a) [.create es] s t := by
  obtain ⟨d, ds, loadedCalls, db, phys, foot, loaded, path⟩ := w
  have grants : creationWitness a s t es := by
    exact ⟨d, ds, loadedCalls, db, phys, foot, loaded, path⟩
  refine .call .create pc ⟨es, db ▸ path⟩ ⟨coverage_checked, grants⟩ ?_
  intro u other
  change ∃ fs, StreamNew.Registered.Runs Quic.StreamNew.RISCV64.engine .linuxRV
    (a.b.inner .linuxRV) s fs u at other
  rw [← db] at other
  obtain ⟨fs, run⟩ := other
  exact (StreamNew.Registered.Path.first_return loaded.geometry Quic.StreamNew.RISCV64.deterministic
    path.1 run.1 path.2 run.2).2

def createTrace (b : Buffers) (l : Layout) (choice : Option Nat) :=
  Quic.StreamNew.RISCV64.trace ⟨b.inner .linuxRV,l,false,choice⟩

theorem child_run (grant : CreateLease a) (e : Loaded load a) (k : Creating a m i s) (res : Supply a m i) :
    ∃ t, StreamNew.Registered.Completed Quic.StreamNew.RISCV64.machine.model a.calls.create (child e k res) (createTrace a.b a.input.layout (StreamNew.selected a.input.layout res.model)) t := by
  obtain ⟨t,w⟩ := Quic.StreamNew.RISCV64.run_complete (create_loaded grant e k res)
  have agree := (k.view.agree e.geometry).trans res.same
  have dec := k.prepared.decode e.geometry res.ok
  have key : StreamNew.Registered.publicKey (p := Quic.StreamNew.RISCV64.buffers (child e k res))
      (child e k res).input =
      ⟨a.b.inner .linuxRV,a.input.layout,false,StreamNew.selected a.input.layout res.model⟩ := by
    unfold StreamNew.Registered.publicKey
    rw [child_layout,child_buffers]
    have pending : (PeerStream.child a.input.layout (initiator a.input) i).pending = false := by
      have bound := initiatorBound a.input
      have := res.ok
      simp only [PeerStream.child,StreamNew.Request.pending,beq_eq_false_iff_ne,Quic.HeapAlloc.noBlock]
      omega
    have pick : StreamNew.selected a.input.layout
        (StreamNew.Registered.stateBytes (bytes a s) (a.b.inner .linuxRV)) =
        StreamNew.selected a.input.layout res.model := agree.choice res.directory.bounds
    change StreamNew.Registered.Public.mk (a.b.inner .linuxRV) a.input.layout (StreamNew.decode
      (StreamNew.Registered.requestBytes (bytes a s) (a.b.inner .linuxRV))).pending
      (StreamNew.selected a.input.layout (StreamNew.Registered.stateBytes (bytes a s) (a.b.inner .linuxRV))) = _
    rw [dec,pending,pick]
  rw [key] at w
  exact ⟨t,w⟩

theorem child_route (grant : CreateLease a) (e : Loaded load a) (k : Creating a m i s) (res : Supply a m i)
    (w : StreamNew.Registered.Completed Quic.StreamNew.RISCV64.machine.model a.calls.create (child e k res) es t) :
    Route engine .linuxRV a.b (children a) [.create es] s t ∧
    es.length ≤ StreamNew.Registered.fuel a.input.layout := by
  refine ⟨creation_route k.pc ⟨child e k res,rfl,rfl,child_buffers e k res,
    rfl,rfl,create_loaded grant e k res,w.ran⟩,?_⟩
  rw [← child_layout e k res]; exact w.bound

end Quic.PeerStream.RISCV64
