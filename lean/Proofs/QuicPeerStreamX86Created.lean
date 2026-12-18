import Expected.QuicPeerStreamX86Children
import Proofs.QuicOnOpenStreamX86Precise
import Proofs.QuicPeerStreamX86Create

namespace Quic.PeerStream.X86_64

open X86
open Quic.Baseline Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

variable {m : Bytes} {i : Nat}

variable {es : List Event}

theorem coverage_checked (os : OS) : coverage os :=
  ⟨lookupChecked os, Quic.StreamNew.X86_64.verified os⟩

theorem creation_route {es} (pc : engine.pc s = some a.b.create)
    (w : creationWitness a s t es) :
    Route engine os.profile a.b (children a) [.create es] s t := by
  obtain ⟨d, ds, loadedCalls, rd, wr, ex, db, loaded, path⟩ := w
  have grants : creationWitness a s t es := by
    exact ⟨d, ds, loadedCalls, rd, wr, ex, db, loaded, path⟩
  refine .call .create pc ⟨es, db ▸ path⟩ ⟨coverage_checked os, grants⟩ ?_
  intro u other
  change ∃ fs, StreamNew.Registered.Runs Quic.StreamNew.X86_64.engine os.profile
    (a.b.inner os.profile) s fs u at other
  rw [← db] at other
  obtain ⟨fs, run⟩ := other
  exact (StreamNew.Registered.Path.first_return loaded.geometry Quic.StreamNew.X86_64.deterministic
    path.1 run.1 path.2 run.2).2

def createTrace (b : Buffers) (l : Layout) (choice : Option Nat) (os : OS) :=
  Quic.StreamNew.X86_64.trace os ⟨b.inner os.profile,l,false,choice⟩

theorem child_run (grant : CreateLease a) (e : Loaded load a) (k : Creating a m i s) (res : Supply a m i) :
    ∃ t, StreamNew.Registered.Completed (Quic.StreamNew.X86_64.machine os).model a.calls.create (child e k res) (createTrace a.b a.input.layout (StreamNew.selected a.input.layout res.model) os) t := by
  obtain ⟨t,w⟩ := Quic.StreamNew.X86_64.run_complete (create_loaded grant e k res)
  have agree := (k.view.agree e.geometry).trans res.same
  have dec := k.prepared.decode e.geometry res.ok
  have key : StreamNew.Registered.publicKey (p := Quic.StreamNew.X86_64.buffers (child e k res))
      (child e k res).input =
      ⟨a.b.inner os.profile,a.input.layout,false,StreamNew.selected a.input.layout res.model⟩ := by
    unfold StreamNew.Registered.publicKey
    rw [child_layout,child_buffers]
    have pending : (PeerStream.child a.input.layout (initiator a.input) i).pending = false := by
      have bound := initiatorBound a.input
      have := res.ok
      simp only [PeerStream.child,StreamNew.Request.pending,beq_eq_false_iff_ne,Quic.HeapAlloc.noBlock]
      omega
    have pick : StreamNew.selected a.input.layout
        (StreamNew.Registered.stateBytes (bytes s.mem) (a.b.inner os.profile)) =
        StreamNew.selected a.input.layout res.model := agree.choice res.directory.bounds
    change StreamNew.Registered.Public.mk (a.b.inner os.profile) a.input.layout (StreamNew.decode
      (StreamNew.Registered.requestBytes (bytes s.mem) (a.b.inner os.profile))).pending
      (StreamNew.selected a.input.layout (StreamNew.Registered.stateBytes (bytes s.mem) (a.b.inner os.profile))) = _
    rw [dec,pending,pick]
  rw [key] at w
  exact ⟨t,w⟩

theorem child_route (grant : CreateLease a) (e : Loaded load a) (k : Creating a m i s) (res : Supply a m i)
    (w : StreamNew.Registered.Completed (Quic.StreamNew.X86_64.machine os).model a.calls.create (child e k res) es t) :
    Route engine os.profile a.b (children a) [.create es] s t ∧
    es.length ≤ StreamNew.Registered.fuel a.input.layout := by
  refine ⟨creation_route (congrArg some k.pc) ⟨child e k res,rfl,rfl,rfl,rfl,rfl,child_buffers e k res,
    create_loaded grant e k res,w.ran⟩,?_⟩
  rw [← child_layout e k res]; exact w.bound

end Quic.PeerStream.X86_64
