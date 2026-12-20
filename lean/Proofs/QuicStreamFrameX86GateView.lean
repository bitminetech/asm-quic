import Expected.QuicStreamFrameX86GateCall
import Proofs.QuicStreamFrameGateInput
import Proofs.QuicStreamFrameX86GateLaunch

namespace Quic.StreamFrame.X86_64
open X86
open Quic.Baseline Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}

theorem LiveGate.gate_key (h : LiveGate a s) (ring : Load os.profile) :
    MayElicit.X86Frame.gateKey s (a.b.child .admission) ring.actualEntry =
      gateKey os.profile a.b ring := by
  apply sameKey
  · intro i
    cases i
    · rfl
    · rfl
    · change s.regs.rsp - 64 = a.b.stackBase os.profile
      rw [h.sp,Geometry.lowStack]
    · exact h.arg0
    · exact h.arg1
    · exact h.arg2
    · exact h.arg3
    · exact h.arg4
  · have eq : resume a.b .gate = (gateKey os.profile a.b ring).continuation := by cases os <;> rfl
    exact h.returning.trans eq

theorem LiveGate.gate_input (e : Loaded l a) (h : LiveGate a s) :
    MayElicit.X86Frame.entryInput s = {a.b.q.gate with needsReference := 1} := by
  have fields : gateInput os.profile a.b (s.mem.readSize .q) =
      {a.b.q.gate with needsReference := 1} := by
    apply h.bank.gateInput_eq e.geometry e.fields
    · exact Quic.TPWrite.X86_64.read_word _
    · exact Quic.TPWrite.X86_64.read_word _
    · cases os <;> exact .head _
  unfold MayElicit.X86Frame.entryInput
  rw [h.arg0,h.arg1,h.arg2,h.arg3]
  exact fields

end Quic.StreamFrame.X86_64
