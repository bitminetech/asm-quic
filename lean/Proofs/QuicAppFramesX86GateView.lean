import Expected.QuicAppFramesX86GateCall
import Proofs.QuicAppFramesGateInput
import Proofs.QuicAppFramesX86GateLaunch

namespace Quic.AppFrames.X86_64
variable {ctx : Registered.GateContext}
open X86
open Quic.Baseline Quic.AppFrames.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}

theorem LiveGate.gate_key (h : LiveGate a s ctx) (ring : Load os.profile) :
    MayElicit.X86Frame.gateKey s (a.b.child .admission) ring.actualEntry =
      gateKey os.profile a.b ring ctx.c := by
  apply sameKey
  · intro i
    cases i
    · rfl
    · rfl
    · change s.regs.rsp - 64 = gateBase os.profile a.b
      rw [h.sp]; rfl
    · exact h.arg0
    · exact h.arg1
    · exact h.arg2
    · exact h.arg3
    · exact h.arg4
  · have eq : resume a.b (gateCall ctx.c) = (gateKey os.profile a.b ring ctx.c).continuation := by cases os <;> cases ctx.c <;> rfl
    exact h.returning.trans eq

theorem LiveGate.gate_input (e : Loaded l a) (h : LiveGate a s ctx) :
    MayElicit.X86Frame.entryInput s = {ctx.gate with needsReference := ctx.c.need} := by
  have fields : gateInput os.profile a.b (s.mem.readSize .q) =
      {ctx.gate with needsReference := ctx.c.need} := by
    apply h.bank.gateInput_eq e.geometry h.values
    · exact Quic.TPWrite.X86_64.read_word _
    · cases os <;> exact .head _
    · intro; cases ctx.c <;> simp [gateSlots,controlSlots,dataSlots]
  unfold MayElicit.X86Frame.entryInput
  rw [h.arg0,h.arg1,h.arg2,h.arg3]
  exact fields

end Quic.AppFrames.X86_64
