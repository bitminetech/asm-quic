import Proofs.QuicOnAckARM64TimerPublic

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

open Arm64
variable {s : Arm64.State}


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}


variable {t : Arm64.State} {es : TimerEvents} {h : TimerStart a s}
  {placement : TimerPlacement a.calls} {e : Loaded l a}

theorem TimerResult.back (result : TimerResult h e placement m es t)
    (bank : Installed os.profile a.b m (bytes s.mem) (saved a.initial))
    (env : TimerEnv a placement) (vec : s.vregs = a.initial.vregs) (plat : reg s 18 = reg a.initial 18)
    : Ending a t ∧
      Installed os.profile a.b (rearmed a.b m) (bytes t.mem) (saved a.initial) := by
  have kept := result.view bank
  have ready : Saved os.profile a.b (bytes t.mem) (saved a.initial) := ⟨kept.value⟩
  have wr := result.frame (h.enter_timer e env)
  have frame : Framed a t := h.writes.extend (wr.weaken (fun _ => timer_allowed))
  have passive : SetLossTimer.RFC9002.ARM64.passive t = SetLossTimer.RFC9002.ARM64.passive s :=
    result.abi.2.2.1
  have sp : t.sp = a.b.fp os.profile := by
    rw [result.abi.1]
    change s.sp = _
    rw [h.sp]
    cases os <;> exact BitVec.sub_zero _
  exact ⟨⟨frame,result.abi.2.1,result.pc,sp,⟨(congrArg (fun z => z.1.vregs) passive).trans vec,
    (congrArg (fun z => z.2.1) passive).trans plat⟩,ready⟩,kept⟩

end Quic.OnAck.ARM64
