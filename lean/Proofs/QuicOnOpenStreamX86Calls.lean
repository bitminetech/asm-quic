import Expected.QuicOnOpenStreamX86Children
import Proofs.QuicOnOpenStreamX86Engine
import Proofs.QuicOnOpenStreamRoute
import Proofs.QuicLookupX86_64Finish
import Proofs.QuicStreamNewX86Complete
import Proofs.QuicAssignIDsX86_64Equal
import Proofs.QuicActionX86_64Equal

namespace Quic.OnOpenStream.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnOpenStream.Registered

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

variable {os : OS} {a : Invocation os} {s t : Cpu}

theorem coverage_checked (os : OS) : coverage os :=
  ⟨Quic.Lookup.X86_64.equal _ .connection,
    Quic.StreamNew.X86_64.verified _, Quic.AssignIDs.X86_64.x86_64_equal _, Quic.Action.X86_64.full _⟩

theorem lookup_route {es} (pc : engine.pc s = some a.b.lookup)
    (w : lookupWitness a s t es) :
    Route engine os.profile a.b (children a) [.conn es] s t := by
  have first : throughLookup (a.b.connBuffers os.profile) s t := by
    obtain ⟨d, ds, db, _, _, _, checked⟩ := w
    rw [← ds, ← db]
    exact checked.first
  refine .call .conn pc first ⟨coverage_checked os, w⟩ ?_
  intro u other
  exact Quic.SetLossTimer.RFC9002.First.unique first other

theorem creation_route {es} (pc : engine.pc s = some a.b.create)
    (w : creationWitness a s t es) :
    Route engine os.profile a.b (children a) [.create es] s t := by
  obtain ⟨d, ds, loadedCalls, db, loaded, path⟩ := w
  have grants : creationWitness a s t es := by
    exact ⟨d, ds, loadedCalls, db, loaded, path⟩
  refine .call .create pc ⟨es, db ▸ path⟩ ⟨coverage_checked os, grants⟩ ?_
  intro u other
  change ∃ fs, StreamNew.Registered.Runs Quic.StreamNew.X86_64.engine os.profile
    (a.b.newBuffers os.profile) s fs u at other
  rw [← db] at other
  obtain ⟨fs, run⟩ := other
  exact (StreamNew.Registered.Path.first_return loaded.geometry Quic.StreamNew.X86_64.deterministic
    path.1 run.1 path.2 run.2).2

theorem assignment_route {es} (pc : engine.pc s = some a.b.assign)
    (w : assignmentWitness a s t es) :
    Route engine os.profile a.b (children a) [.assign es] s t := by
  have run := w.choose_spec.2.2
  refine .call .assign pc ⟨es, run⟩ ⟨coverage_checked os, w⟩ ?_
  intro u other
  change ∃ fs, throughIDs a s u fs at other
  obtain ⟨fs, r⟩ := other
  exact (Quic.AssignIDs.X86_64.deterministic run r).2

theorem action_route {es} (pc : engine.pc s = some a.b.action)
    (w : actionWitness a s t es) :
    Route engine os.profile a.b (children a) [.action es] s t := by
  refine .call .action pc ⟨es, w.2⟩ ⟨coverage_checked os, w⟩ ?_
  intro u other
  change ∃ fs, throughAction a s u fs at other
  obtain ⟨fs, r⟩ := other
  exact (Quic.Action.X86_64.Executes.unique w.2 r).2

end Quic.OnOpenStream.X86_64
