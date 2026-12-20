import Expected.QuicAppFramesARM64GateCall
import Proofs.QuicAppFramesGateInput
import Proofs.QuicAppFramesARM64GateLaunch

namespace Quic.AppFrames.ARM64
variable {ctx : Registered.GateContext}
open Quic.Baseline Quic.AppFrames.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}

theorem LiveGate.gate_key (h : LiveGate a s ctx) (ring : Load os.profile) :
    MayElicit.ARM64Frame.gateKey s (a.b.child .admission) ring.actualEntry =
      gateKey os.profile a.b ring ctx.c := by
  apply sameKey
  · intro i
    cases i
    · rfl
    · rfl
    · change s.sp - 64 = gateBase os.profile a.b
      rw [h.sp]; rfl
    · exact h.arg0
    · exact h.arg1
    · exact h.arg2
    · exact h.arg3
    · exact h.arg4
  · have eq : resume a.b (gateCall ctx.c) = (gateKey os.profile a.b ring ctx.c).continuation := by cases os <;> cases ctx.c <;> rfl
    exact h.returning.trans eq

theorem LiveGate.gate_input (e : Loaded l a) (h : LiveGate a s ctx) :
    MayElicit.ARM64Frame.entryInput s = {ctx.gate with needsReference := ctx.c.need} := by
  have fields : gateInput os.profile a.b s.mem.read64 =
      {ctx.gate with needsReference := ctx.c.need} := by
    apply h.bank.gateInput_eq e.geometry h.values
    · exact Quic.TPWrite.ARM64.read_word _
    · cases os <;> exact .head _
    · cases os <;> intro <;> contradiction
  unfold MayElicit.ARM64Frame.entryInput
  have a0 : MayElicit.ARM64Frame.reg s 0 = a.b.connection := h.arg0
  have a1 : MayElicit.ARM64Frame.reg s 1 = a.b.packet+40 := h.arg1
  have a2 : MayElicit.ARM64Frame.reg s 2 = gateSpace os.profile a.b := h.arg2
  have a3 : MayElicit.ARM64Frame.reg s 3 = localPtr os.profile a.b 48 := h.arg3
  rw [a0,a1,a2,a3]
  exact fields

end Quic.AppFrames.ARM64
