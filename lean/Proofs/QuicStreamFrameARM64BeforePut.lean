import Proofs.QuicStreamFramePutSlots
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64PutSites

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

variable {j : Field} {fit : representable a.b.q}

theorem savedOutside (s : Arm64.State) (os : OS) : SavedOutside os.profile (saved s) := by
  cases os <;> simp [SavedOutside,saved,bodyStart,Quic.HeapAlloc.ARM64.OS.profile] <;> decide

structure Staged {os : OS} (a : Invocation os) (fit : representable a.b.q)
    (j : Field) (t : Arm64.State) : Prop where
  bank : Installed os.profile a.b (bytes a.initial.mem) (bytes t.mem) (putSlots os.profile (saved a.initial))
  prior : j = .streamOffset → Encoded os.profile a.b fit .streamID (bytes t.mem)

structure BeforePut {os : OS} (a : Invocation os) (fit : representable a.b.q)
    (j : Field) (t : Arm64.State) : Prop where
  active : Active a t (callOffset j.call)
  staged : Staged a fit j t
  arg : reg t 0 = (j.input a.b)
  cap : reg t 1 = (Field.cap os.profile a.b)
  out : reg t 2 = (j.out os.profile a.b)

theorem putLink (e : Loaded l a) (j : Field) :
    resume a.b j.call = continuation (a.calls (j.site os.profile)) := by
  rw [resume_eq e,j.callSite]

theorem enterPut (e : Loaded l a) (z : PutImage a) (h : BeforePut a fit j s) :
    let t := (invoke a.b j.call s)
    Path engine os.profile a.b [callEvent a.b j.call] s t ∧
      AtPut a j t ∧ Staged a fit j t := by
  intro t
  have act := h.active
  have path := invokePath j.call e act.frame act.pc act.live
  have top : childSP os.profile a.b = a.b.fp os.profile := by
    rw [childSP,show os.profile.stack = 0 by cases os <;> rfl]
    simp
  have pc : t.pc = a.b.child .varint := congrArg a.b.child j.callKind
  exact ⟨path,⟨act.frame,fit,h.staged.bank.restrict (by simp),h.staged.bank.capacity,pc,
    act.live,act.sp.trans top.symm,h.arg,h.cap,h.out,putLink e j⟩,
    h.staged.bank,h.staged.prior⟩

end Quic.StreamFrame.ARM64
