import Proofs.QuicFrameStreamAfter
import Proofs.QuicOnStreamFrameRISCV64Complete
import Proofs.QuicFrameStreamRISCV64Grant

noncomputable section
namespace Quic.FrameStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


variable {h : Header}

def childLog (e : Loaded load a) (o : Owned a.input) (k : Looking a h s) (ms : List SegmentAdd.Move) :=
  Quic.OnStreamFrame.RISCV64.history (nested e o k) (snapshot e o k).owned ms

theorem child (e : Loaded load a) (lease : Lease a) (o : Owned a.input) (k : Looking a h s)
    (ms : List SegmentAdd.Move) (plan : OnStreamFrame.Registered.Scheduled (snapshot e o k).owned ms) :
    ∃ t m, Route engine .linuxRV a.b (children a) [.receiver (childLog e o k ms)] s t ∧
      OnStreamFrame.Registered.cost (childLog e o k ms) ≤ allowance a.b.capacity o.layout o.rx ∧
      Quic.OnStreamFrame.RISCV64.Done 0 (nested e o k) m t ∧
      AfterCall .linuxRV a.b (bytes a s) (bytes a t) ∧
      reg t .x10 = 0 ∧ Answer o (bytes a t) := by
  have granted := ready e lease o k
  obtain ⟨t,m,ret,done⟩ := Quic.OnStreamFrame.RISCV64.totalFramed granted.1 granted.2.1 granted.2.2.1 granted.2.2.2
    (snapshot e o k).owned ms plan
  have path := done.route
  obtain ⟨first,unique⟩ := OnStreamFrame.Registered.Route.complete path
    (OnStreamFrame.Registered.Geometry.separate granted.1.geometry) Quic.OnStreamFrame.RISCV64.deterministic done.stop
  obtain ⟨error,arena⟩ := receiverResult (snapshot e o k) e.geometry
  refine ⟨t,m,?_,Nat.le_trans done.bound (allowanceBound (snapshot e o k) e.geometry),
    ret,done.preserve,done.result.status,?_,?_⟩
  · apply Route.call .receiver k.pc ((sameRun (snapshot e o k).resources).mpr first)
    · exact ⟨Quic.OnStreamFrame.RISCV64.verified,h,(snapshot e o k).resources,
        (snapshot e o k).owned,childLog e o k ms,rfl,granted,path⟩
    · exact fun u run => unique u ((sameRun (snapshot e o k).resources).mp run)
  · exact fun i hi => (done.result.state i hi).trans (arena i hi)
  · exact done.result.error.trans (congrArg (BitVec.ofNat 64) error)

end Quic.FrameStream.RISCV64
