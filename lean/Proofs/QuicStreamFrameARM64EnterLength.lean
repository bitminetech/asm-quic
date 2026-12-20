import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64StageSize

namespace Quic.StreamFrame.ARM64
open Quic.Baseline Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {fit : representable a.b.q}

theorem lengthLink (e : Loaded l a) :
    resume a.b .dataSize = continuation (a.calls (lengthSite os.profile)) :=
  resume_eq e .dataSize

theorem enterLength (e : Loaded l a) (h : BeforeLength a fit s) :
    let t := invoke a.b .dataSize s
    Path engine os.profile a.b [callEvent a.b .dataSize] s t ∧
      AtLength a fit t ∧
      Setup os.profile a.b fit (bytes a.initial.mem) (bytes t.mem) (saved a.initial) (sizeSlots a.b.q fit) := by
  intro t
  have act := h.active
  have path := invokePath .dataSize e act.frame act.pc act.live
  have top : childSP os.profile a.b = a.b.fp os.profile := by
    rw [childSP,show os.profile.stack = 0 by cases os <;> rfl]
    simp
  have prep : Setup os.profile a.b fit (bytes a.initial.mem) (bytes t.mem) (saved a.initial)
      (sizeSlots a.b.q fit) := h.setup
  have val := prep.get (i := 40) (w := lengthValue a.b.q fit) (by simp [sizeSlots,lengthSlots])
  exact ⟨path,⟨act.frame,prep.bank.restrict (by simp),val,rfl,
    act.live,act.sp.trans top.symm,h.arg,h.out,lengthLink e⟩,prep⟩

end Quic.StreamFrame.ARM64
