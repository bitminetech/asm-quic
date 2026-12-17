import Expected.QuicOnOpenStreamRISCV64Children
import Proofs.QuicOnOpenStreamRISCV64Engine
import Proofs.QuicOnOpenStreamRoute
import Proofs.QuicLookupRISCV64Finish
import Proofs.QuicStreamNewRISCV64Complete
import Proofs.QuicAssignIDsRISCV64Equal
import Proofs.QuicActionRISCV64Equal

noncomputable section
namespace Quic.OnOpenStream.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnOpenStream.Registered

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

variable {a : Invocation} {s t : RAMMachine}

theorem coverage_checked : coverage :=
  ⟨Quic.Lookup.RVBody.equal .connection,
    Quic.StreamNew.RISCV64.verified, Quic.AssignIDs.RISCV64.linux_equal, Quic.Action.RISCV64.linux_equal⟩

theorem lookup_route {es} (pc : engine.pc s = some a.b.lookup)
    (w : lookupWitness a s t es) :
    Route engine .linuxRV a.b (children a) [.conn es] s t := by
  have first : throughLookup (a.b.connBuffers .linuxRV) s t := by
    obtain ⟨d, ds, db, _, _, _, _, checked⟩ := w
    rw [← ds, ← db]
    exact checked.first
  refine .call .conn pc first ⟨coverage_checked, w⟩ ?_
  intro u other
  exact Quic.SetLossTimer.RFC9002.First.unique first other

theorem creation_route {es} (pc : engine.pc s = some a.b.create)
    (w : creationWitness a s t es) :
    Route engine .linuxRV a.b (children a) [.create es] s t := by
  obtain ⟨d, ds, loadedCalls, db, phys, loaded, path⟩ := w
  have grants : creationWitness a s t es := by
    exact ⟨d, ds, loadedCalls, db, phys, loaded, path⟩
  refine .call .create pc ⟨es, db ▸ path⟩ ⟨coverage_checked, grants⟩ ?_
  intro u other
  change ∃ fs, StreamNew.Registered.Runs Quic.StreamNew.RISCV64.engine .linuxRV
    (a.b.newBuffers .linuxRV) s fs u at other
  rw [← db] at other
  obtain ⟨fs, run⟩ := other
  exact (StreamNew.Registered.Path.first_return loaded.geometry Quic.StreamNew.RISCV64.deterministic
    path.1 run.1 path.2 run.2).2

theorem assignment_route {es} (pc : engine.pc s = some a.b.assign)
    (w : assignmentWitness a s t es) :
    Route engine .linuxRV a.b (children a) [.assign es] s t := by
  have run := w.choose_spec.2.2.2
  refine .call .assign pc ⟨es, run⟩ ⟨coverage_checked, w⟩ ?_
  intro u other
  change ∃ fs, throughIDs a s u fs at other
  obtain ⟨fs, r⟩ := other
  exact (Quic.AssignIDs.RISCV64.execute_deterministic run.1 r.1 run.2.1 r.2.1 run.2.2 r.2.2).2

theorem action_route {es} (pc : engine.pc s = some a.b.action)
    (w : actionWitness a s t es) :
    Route engine .linuxRV a.b (children a) [.action es] s t := by
  refine .call .action pc ⟨es, w.2⟩ ⟨coverage_checked, w⟩ ?_
  intro u other
  change ∃ fs, throughAction a s u fs at other
  obtain ⟨fs, r⟩ := other
  exact (Quic.Action.RISCV64.Executes.unique w.2 r).2

end Quic.OnOpenStream.RISCV64
