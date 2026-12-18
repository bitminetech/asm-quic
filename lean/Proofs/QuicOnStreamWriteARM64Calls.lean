import Expected.QuicOnStreamWriteARM64Children
import Proofs.QuicOnStreamWriteARM64Engine
import Proofs.QuicOnStreamWriteRoute
import Proofs.QuicLookupARM64Finish
import Proofs.QuicHeapAllocARM64Baseline
import Proofs.QuicCopyARM64Baseline
import Proofs.QuicStreamResetLocalARM64
import Proofs.QuicOnStreamWriteARM64ChildUnique
import Proofs.QuicOnStreamWriteARM64CopyUnique

namespace Quic.OnStreamWrite.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnStreamWrite.Registered

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

variable {os : OS} {a : Invocation os} {s t : State}

theorem coverage_checked (os : OS) : coverage os :=
  ⟨Quic.Lookup.ARM64.equal _ .stream,
    (by cases os <;> first
      | exact Quic.HeapAlloc.ARM64.linux_equal
      | exact Quic.HeapAlloc.ARM64.macos_equal
      | exact Quic.HeapAlloc.ARM64.windows_equal),
    (by cases os <;> first
      | exact Quic.Copy.ARM64.linux_equal
      | exact Quic.Copy.ARM64.macos_equal
      | exact Quic.Copy.ARM64.windows_equal),
    Quic.StreamResetLocal.ARM64.implements os⟩

theorem lookup_route {es} (pc : engine.pc s = some a.b.lookup)
    (w : lookupWitness a s t es) :
    Route engine os.profile a.b (children a) [.lookup es] s t := by
  have first : throughLookup (a.b.lookupBuffers os.profile) s t := by
    obtain ⟨d, ds, db, _, _, _, checked⟩ := w
    rw [← ds, ← db]
    exact checked.first
  refine .call .lookup pc first ⟨coverage_checked os, w⟩ ?_
  intro u other
  exact Quic.SetLossTimer.RFC9002.First.unique first other

theorem alloc_route {es} (geo : Geometry os.profile a.b)
    (ret : (a.b.allocBuffers os.profile).continuation = continuation a.calls.alloc)
    (pc : engine.pc s = some a.b.alloc) (w : allocationWitness a s t es) :
    Route engine os.profile a.b (children a) [.alloc es] s t := by
  have run : transition a .alloc s t := ⟨es, w.choose_spec.2.2.2⟩
  exact .call .alloc pc run ⟨coverage_checked os, w⟩ (fun _ => allocUnique geo ret run)

theorem copy_route {es} (pc : engine.pc s = some a.b.copy)
    (w : copyWitness a s t es) :
    Route engine os.profile a.b (children a) [.copy es] s t := by
  have run : transition a .copy s t := ⟨w.choose, w.choose_spec.1⟩
  exact .call .copy pc run ⟨coverage_checked os, w⟩ (fun _ => copyUnique run)

theorem reset_route {es} (geo : Geometry os.profile a.b)
    (pc : engine.pc s = some a.b.reset) (w : resetWitness a s t es) :
    Route engine os.profile a.b (children a) [.reset es] s t := by
  have run : transition a .reset s t := by
    obtain ⟨d, ds, _, _, db, ready, path, _⟩ := w
    refine ⟨es, ?_⟩
    unfold throughReset
    rw [← db, ← ds]
    exact ⟨path.1, path.2.trans ready.loaded.ret.symm⟩
  exact .call .reset pc run ⟨coverage_checked os, w⟩ (fun _ => resetUnique geo run)

end Quic.OnStreamWrite.ARM64
