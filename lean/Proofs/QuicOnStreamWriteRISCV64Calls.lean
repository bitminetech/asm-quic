import Expected.QuicOnStreamWriteRISCV64Children
import Proofs.QuicOnStreamWriteRISCV64Engine
import Proofs.QuicOnStreamWriteRoute
import Proofs.QuicLookupRISCV64Finish
import Proofs.QuicHeapAllocRISCV64
import Proofs.QuicCopyRISCV64Baseline
import Proofs.QuicStreamResetLocalRISCV64
import Proofs.QuicOnStreamWriteRISCV64ChildUnique
import Proofs.QuicOnStreamWriteRISCV64CopyUnique

noncomputable section
namespace Quic.OnStreamWrite.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnStreamWrite.Registered

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

variable {a : Invocation} {s t : RAMMachine}

theorem coverage_checked : coverage :=
  ⟨Quic.Lookup.RVBody.equal .stream,
    Quic.HeapAlloc.RISCV64.linux_equal,
    Quic.Copy.RISCV64.linux_equal,
    Quic.StreamResetLocal.RISCV64.implements⟩

theorem lookup_route {es} (pc : engine.pc s = some a.b.lookup)
    (w : lookupWitness a s t es) :
    Route engine .linuxRV a.b (children a) [.lookup es] s t := by
  have first : throughLookup (a.b.lookupBuffers .linuxRV) s t := by
    obtain ⟨d, ds, db, _, _, _, _, checked⟩ := w
    rw [← ds, ← db]
    exact checked.first
  refine .call .lookup pc first ⟨coverage_checked, w⟩ ?_
  intro u other
  exact Quic.SetLossTimer.RFC9002.First.unique first other

theorem alloc_route {es} (geo : Geometry .linuxRV a.b)
    (ret : (a.b.allocBuffers .linuxRV).continuation = continuation a.calls.alloc)
    (pc : engine.pc s = some a.b.alloc) (w : allocationWitness a s t es) :
    Route engine .linuxRV a.b (children a) [.alloc es] s t := by
  have run : transition a .alloc s t := ⟨es, w.choose_spec.2.2.2.2⟩
  exact .call .alloc pc run ⟨coverage_checked, w⟩ (fun _ => allocUnique geo ret run)

theorem copy_route {es} (pc : engine.pc s = some a.b.copy)
    (w : copyWitness a s t es) :
    Route engine .linuxRV a.b (children a) [.copy es] s t := by
  have run : transition a .copy s t := ⟨w.choose, w.choose_spec.1⟩
  exact .call .copy pc run ⟨coverage_checked, w⟩ (fun _ => copyUnique run)

theorem reset_route {es} (geo : Geometry .linuxRV a.b)
    (pc : engine.pc s = some a.b.reset) (w : resetWitness a s t es) :
    Route engine .linuxRV a.b (children a) [.reset es] s t := by
  have run : transition a .reset s t := by
    obtain ⟨d, ds, _, _, db, _, ready, path, _⟩ := w
    refine ⟨es, ?_⟩
    unfold throughReset
    rw [← db, ← ds]
    exact ⟨path.2.1, path.2.2.trans (congrArg some ready.loaded.ret.symm)⟩
  exact .call .reset pc run ⟨coverage_checked, w⟩ (fun _ => resetUnique geo run)

end Quic.OnStreamWrite.RISCV64
