import Proofs.QuicOnOpenStreamARM64Grant
import Proofs.QuicOnOpenStreamARM64Calls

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

namespace System
open Quic.Lookup.ARM64

theorem kept {o : Quic.Lookup.ARM64.OS} (d : Call o .connection)
    {es} (h : Lookup.Witness (model o .connection) d t es) :
    t.tpidrEl0 = d.s.tpidrEl0 ∧ t.fpsr = d.s.fpsr ∧
    ∀ v w, d.s.mem.canRead v w = true → t.mem.canRead v w = true := by
  obtain ⟨u,xs,r⟩ := invoke (launched d)
  obtain ⟨run,abi⟩ := exitRun d r
  have route : Quic.Lookup.ARM64.Route d d.s (trace d.d.b xs) (finish d u) :=
    .append (.append (setupRun d) r.path) run
  have canon : Lookup.Returned (model o .connection) d (finish d u) :=
    ⟨route.first,abi.2.1⟩
  have same := Quic.SetLossTimer.RFC9002.First.unique h.first canon
  change t = finish d u at same
  rw [same]
  exact ⟨r.system.1,r.system.2,(keptAfter d r).readable⟩

end System

end Quic.OnOpenStream.ARM64
