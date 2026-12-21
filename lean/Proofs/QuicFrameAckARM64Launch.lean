import Proofs.QuicFrameAckChange
import Proofs.QuicFrameAckARM64Invoke
import Proofs.QuicFrameAckARM64Setup

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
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
variable {m : Bytes}

variable {slots temps : Slots}

structure Launched (a : Invocation os) (m : Bytes) (slots temps : Slots)
    (j : Call) (s : Arm64.State) : Prop where
  frame : Framed a s
  bank : Working os.profile a.b m (bytes s.mem) slots temps
  pc : s.pc = a.b.child j.kind
  sp : s.sp = childSP os.profile a.b
  link : reg s 30 = resume a.b j
  live : s.status = .Running

theorem launch {q : Input} (j : Call) (e : Loaded l a) (act : Active a q s (callOffset j))
    (bank : Working os.profile a.b m (bytes s.mem) slots temps) :
    let t := invoke a.b j s
    Path engine os.profile a.b [callEvent a.b j] s t ∧ Launched a m slots temps j t := by
  intro t
  have path := invokePath j e act.frame act.pc act.live
  have top : childSP os.profile a.b = a.b.fp os.profile := by
    rw [childSP,show os.profile.stack = 0 by cases os <;> rfl]
    simp
  exact ⟨path,act.frame,bank,rfl,act.sp.trans top.symm,rfl,act.live⟩

end Quic.FrameAck.ARM64
