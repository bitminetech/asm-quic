import Proofs.QuicOnAckDetectLink
import Expected.QuicOnAckARM64DetectEnv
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

structure AtDetect (a : Invocation os) (m : Bytes) (slots : List (Nat × Address)) (v : Address) (s : Arm64.State) : Prop
    extends Launched a m (detectSlots os.profile a.b v slots) .detect s where
  stateArg : s.readReg64 (.gpr 0) = a.b.arena
  arg : s.readReg64 (.gpr 1) = detectArg os.profile a.b

theorem enterDetect (e : Loaded l a) (h : Active a q s (callOffset .detect))
    (bank : Installed os.profile a.b m (bytes s.mem) (detectSlots os.profile a.b v slots))
    (stateArg : s.readReg64 (.gpr 0) = a.b.arena)
    (arg : s.readReg64 (.gpr 1) = detectArg os.profile a.b) :
    let t := invoke a.b .detect s
    Path engine os.profile a.b [callEvent a.b .detect] s t ∧ AtDetect a m slots v t := by
  intro t
  have start := launch .detect e h bank
  exact ⟨start.1,start.2,stateArg,arg⟩

theorem AtDetect.make (h : AtDetect a m slots v s) (e : Loaded l a)
    {x : DetectLoss.Expected.Input} {r : DetectLoss.Registered.Ring}
    (data : ∃ input : DetectLoss.Registered.Input (bytes s.mem) (detectBuffers os.profile a.b),
      DetectLoss.Registered.Storage input ∧ input.c = a.b.conn ∧ input.x = x ∧ input.ring = r) :
    ∃ b : DetectLoss.Machine.ARM64.Invocation os, DetectContext a s b ∧ DetectLoss.Registered.Storage b.input ∧ b.input.c = a.b.conn ∧ b.input.x = x ∧ b.input.ring = r := by
  let raw : DetectLoss.Registered.Buffers :=
    ⟨(a.calls (Call.detect.index os.profile)).actualEntry,reg s 0,reg s 1,s.sp,reg s 30,a.b.extent⟩
  have eq : raw = detectBuffers os.profile a.b := by
    unfold raw detectBuffers
    rw [← Call.detect.target e.located]
    have stateArg : reg s 0 = a.b.arena := h.stateArg
    have arg : reg s 1 = detectArg os.profile a.b := h.arg
    rw [stateArg,arg,h.link,h.sp]
    cases os <;> rfl
  rw [← eq] at data
  obtain ⟨input,resident⟩ := data
  exact ⟨⟨s,(a.calls (Call.detect.index os.profile)),a.b.extent,input⟩,
    ⟨rfl,rfl,eq⟩,resident⟩

end Quic.OnAck.ARM64
