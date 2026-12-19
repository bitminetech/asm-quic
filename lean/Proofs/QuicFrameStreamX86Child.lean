import Proofs.QuicFrameStreamAfter
import Proofs.QuicOnStreamFrameX86Complete
import Proofs.QuicFrameStreamX86Grant

namespace Quic.FrameStream.X86_64

open X86
open Quic.Baseline Quic.FrameStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


variable {h : Header}

def childLog (e : Loaded load a) (o : Owned a.input) (k : Looking a h s) (ms : List SegmentAdd.Move) :=
  Quic.OnStreamFrame.X86_64.history (nested e o k) (snapshot e o k).owned ms

theorem child (e : Loaded load a) (lease : Lease a) (o : Owned a.input) (k : Looking a h s)
    (ms : List SegmentAdd.Move) (plan : OnStreamFrame.Registered.Scheduled (snapshot e o k).owned ms) :
    ∃ t m, Route engine os.profile a.b (children a) [.receiver (childLog e o k ms)] s t ∧
      OnStreamFrame.Registered.cost (childLog e o k ms) ≤ allowance a.b.capacity o.layout o.rx ∧
      Quic.OnStreamFrame.X86_64.Done 0 (nested e o k) m t ∧
      AfterCall os.profile a.b (bytes s.mem) (bytes t.mem) ∧
      t.regs.rax = 0 ∧ Answer o (bytes t.mem) := by
  have granted := ready e lease o k
  obtain ⟨t,m,ret,done⟩ := Quic.OnStreamFrame.X86_64.totalFramed granted.1 granted.2.1 granted.2.2.1 granted.2.2.2
    (snapshot e o k).owned ms plan
  have path := done.route
  obtain ⟨first,unique⟩ := OnStreamFrame.Registered.Route.complete path
    (OnStreamFrame.Registered.Geometry.separate granted.1.geometry) Quic.OnStreamFrame.X86_64.deterministic done.stop
  obtain ⟨error,arena⟩ := receiverResult (snapshot e o k) e.geometry
  refine ⟨t,m,?_,Nat.le_trans done.bound (allowanceBound (snapshot e o k) e.geometry),
    ret,done.preserve,done.result.status,?_,?_⟩
  · apply Route.call .receiver (congrArg some k.pc) ((sameRun (snapshot e o k).resources).mpr first)
    · exact ⟨Quic.OnStreamFrame.X86_64.verified os,h,(snapshot e o k).resources,
        (snapshot e o k).owned,childLog e o k ms,rfl,granted,path⟩
    · exact fun u run => unique u ((sameRun (snapshot e o k).resources).mp run)
  · exact fun i hi => (done.result.state i hi).trans (arena i hi)
  · exact done.result.error.trans (congrArg (BitVec.ofNat 64) error)

end Quic.FrameStream.X86_64
