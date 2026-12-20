import Expected.QuicStreamFrameARM64GateCall
import Proofs.QuicStreamFrameGateInput
import Proofs.QuicStreamFrameARM64GateLaunch

namespace Quic.StreamFrame.ARM64
open Quic.Baseline Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}

theorem LiveGate.gate_key (h : LiveGate a s) (ring : Load os.profile) :
    MayElicit.ARM64Frame.gateKey s (a.b.child .admission) ring.actualEntry =
      gateKey os.profile a.b ring := by
  apply sameKey
  · intro i
    cases i
    · rfl
    · rfl
    · change s.sp - 64 = a.b.stackBase os.profile
      rw [h.sp,Geometry.lowStack]
    · exact h.arg0
    · exact h.arg1
    · exact h.arg2
    · exact h.arg3
    · exact h.arg4
  · have eq : resume a.b .gate = (gateKey os.profile a.b ring).continuation := by cases os <;> rfl
    exact h.returning.trans eq

theorem LiveGate.gate_input (e : Loaded l a) (h : LiveGate a s) :
    MayElicit.ARM64Frame.entryInput s = {a.b.q.gate with needsReference := 1} := by
  have fields : gateInput os.profile a.b s.mem.read64 =
      {a.b.q.gate with needsReference := 1} := by
    apply h.bank.gateInput_eq e.geometry e.fields
    · exact Quic.TPWrite.ARM64.read_word _
    · exact Quic.TPWrite.ARM64.read_word _
    · cases os <;> exact .head _
  unfold MayElicit.ARM64Frame.entryInput
  have a0 : MayElicit.ARM64Frame.reg s 0 = a.b.connection := h.arg0
  have a1 : MayElicit.ARM64Frame.reg s 1 = a.b.packet+40 := h.arg1
  have a2 : MayElicit.ARM64Frame.reg s 2 = a.b.request+40 := h.arg2
  have a3 : MayElicit.ARM64Frame.reg s 3 = localPtr os.profile a.b 112 := h.arg3
  rw [a0,a1,a2,a3]
  exact fields

end Quic.StreamFrame.ARM64
