import Proofs.QuicOnStreamWriteRISCV64LookupEntry
import Proofs.QuicOnStreamWriteRISCV64Calls

noncomputable section
namespace Quic.OnStreamWrite.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

namespace System
open Quic.Lookup.RVBody

theorem kept (d : Call .stream) {es} (h : Lookup.Witness (model .stream) d t es) :
    RetainsRAM d.g.s t ∧ ∀ i, d.g.footprint i → d.g.s.mem[i]? = t.mem[i]? := by
  obtain ⟨u,xs,r⟩ := invoke (Quic.Lookup.RVBody.admit d (launched d))
  obtain ⟨run,abi⟩ := exitRun d r
  have route : Quic.Lookup.RVBody.Route d d.g.s (trace .stream d.g.d.b xs) (finish d u) :=
    (((setupRun d).1).append r.path).append run
  have canon : Lookup.Returned (model .stream) d (finish d u) := ⟨route.first,abi.1⟩
  have same := Quic.SetLossTimer.RFC9002.First.unique h.first canon
  change t = finish d u at same
  rw [same]
  exact ⟨(afterCall d r).1.retains,(afterCall d r).1.footprint⟩

end System

end Quic.OnStreamWrite.RISCV64
