import Proofs.QuicOnAckGoneLink
import Expected.QuicOnAckARM64GoneEnv
import Proofs.QuicOnAckARM64Launch

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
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

variable {slots : List (Nat × Address)} {v : Address} {q : Request}

structure AtGone (a : Invocation os) (m : Bytes) (slots : List (Nat × Address)) (v : Address) (s : Arm64.State) : Prop
    extends Launched a m (goneSlots os.profile a.b v slots) .retire s where
  stateArg : s.readReg64 (.gpr 0) = a.b.arena
  arg : s.readReg64 (.gpr 1) = recordIn os.profile a.b

theorem enterGone (e : Loaded l a) (h : Active a q s (callOffset .retire))
    (bank : Installed os.profile a.b m (bytes s.mem) (goneSlots os.profile a.b v slots))
    (stateArg : s.readReg64 (.gpr 0) = a.b.arena)
    (arg : s.readReg64 (.gpr 1) = recordIn os.profile a.b) :
    let t := invoke a.b .retire s
    Path engine os.profile a.b [callEvent a.b .retire] s t ∧ AtGone a m slots v t := by
  intro t
  have start := launch .retire e h bank
  exact ⟨start.1,start.2,stateArg,arg⟩

theorem AtGone.make (h : AtGone a m slots v s) (e : Loaded l a)
    (data : ∃ input : RecordGone.Registered.Input (bytes s.mem) (goneBuffers os.profile a.b),
      RecordGone.Registered.Resident input) :
    ∃ b : RecordGone.ARM64.Invocation os, GoneContext a s b ∧ RecordGone.Registered.Resident b.input := by
  let raw : RecordGone.Registered.Buffers :=
    ⟨(a.calls (Call.retire.index os.profile)).actualEntry,reg s 0,reg s 1,s.sp,reg s 30,a.b.extent⟩
  have eq : raw = goneBuffers os.profile a.b := by
    unfold raw goneBuffers
    rw [← Call.retire.target e.located]
    have stateArg : reg s 0 = a.b.arena := h.stateArg
    have arg : reg s 1 = recordIn os.profile a.b := h.arg
    rw [stateArg,arg,h.link,h.sp]
    cases os <;> rfl
  rw [← eq] at data
  obtain ⟨input,resident⟩ := data
  exact ⟨⟨s,(a.calls (Call.retire.index os.profile)),a.b.extent,input⟩,
    ⟨rfl,rfl,eq⟩,resident⟩

end Quic.OnAck.ARM64
