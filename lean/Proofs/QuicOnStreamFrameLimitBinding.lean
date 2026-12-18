import Proofs.QuicOnStreamFrameLimitGeometry
import Proofs.QuicOnStreamFrameBinding

namespace Quic.OnStreamFrame.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.StreamFree.Registered (wordAt)
open Quic.Put24.Contract (Profile Load)

variable {p : Profile} {b : Buffers} {l : Load p} {c : Calls p} {mem m : Bytes}

def limitOff : Profile → Nat
  | .linuxArm | .windowsArm | .macosArm => 124
  | .linuxRV => 112
  | _ => 126

theorem limitIdentity (r : Resolved l c) :
    c.limits.linkedEntry = RxLimits.linkedEntry p ∧ c.limits.linkedCall ∈ RxLimits.linkedCalls p := by
  refine ⟨r.limits.1, ?_⟩
  rw [r.limits.2.1]
  cases p <;> decide +kernel

theorem limitCall (e : Located l c b) (r : Resolved l c)
    (link : l.linkedEntry = (linkMap p).entry) :
    c.limits.actualCall = b.entry + BitVec.ofNat 64 (limitOff p) := by
  have h : (linkMap p).limits.site = (linkMap p).entry + BitVec.ofNat 64 (limitOff p) := by
    cases p <;> decide +kernel
  rw [c.limits.callIdentity,e.entry,l.entryIdentity,link,r.limits.2.1,r.limits.2.2,h]
  ac_rfl

theorem limitReturn (e : Located l c b) (r : Resolved l c)
    (link : l.linkedEntry = (linkMap p).entry) :
    RxLimits.returnPC c.limits = b.limitsResume p := by
  unfold RxLimits.returnPC RxLimits.address
  rw [limitCall e r link,BitVec.add_assoc]
  cases p <;> rfl

end Quic.OnStreamFrame.Registered
