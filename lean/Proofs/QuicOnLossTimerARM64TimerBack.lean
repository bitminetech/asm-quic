import Proofs.QuicOnLossTimerARM64TimerEffect
import Proofs.QuicOnLossTimerTimerInputs
import Expected.QuicOnLossTimerARM64TimerEnv
import Expected.QuicOnLossTimerARM64TimerRun

namespace Quic.OnLossTimer.ARM64

open Arm64
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : State}


open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {k : ArmSite} {u : TimerPlacement a.calls k}


open Quic.SetLossTimer (lossTimerOffset)
variable {h : TimerStart a k s} {e : Loaded l a} {es : List TimerEvent} {m : Bytes}

structure ReturnFrame (a : Invocation os) (s : State) (pc : Nat) : Prop where
  here : At a s pc
  sp : s.sp = frameBase a.b
  bank : Spill (saveBase a.b) (saved a) (bytes s.mem)
  vector : s.vregs = a.initial.vregs
  reserved : s.regs.read 18 = a.initial.regs.read 18 ∧ reg s 31 = reg a.initial 31
  x25 : reg s 25 = reg a.initial 25
  x26 : reg s 26 = reg a.initial 26
  x27 : reg s 27 = reg a.initial 27
  x28 : reg s 28 = reg a.initial 28

structure AfterTidy (a : Invocation os) (s : State) (pc : Nat) (m : Bytes) : Prop
    extends ReturnFrame a s pc where
  view : View a.b (bytes s.mem) m
  state : reg s 24 = a.b.state
  conn : reg s 19 = a.b.connection

structure TimerSaved (a : Invocation os) (s : State) : Prop where
  bank : Saved a (bytes s.mem)
  vector : s.vregs = a.initial.vregs
  reserved : s.regs.read 18 = a.initial.regs.read 18 ∧ reg s 31 = reg a.initial 31
  x25 : reg s 25 = reg a.initial 25
  x26 : reg s 26 = reg a.initial 26
  x27 : reg s 27 = reg a.initial 27
  x28 : reg s 28 = reg a.initial 28

def timerNext (os : OS) (k : ArmSite) := callOffset os.profile k.index + os.profile.callLength

theorem TimerResult.back (r : TimerResult h e u m es t) (env : TimerEnv a u) (c : TimerSaved a s) :
    ReturnFrame a t (timerNext os k) := by
  have wr := r.frame (h.enter_timer e env)
  have spill : Spill (saveBase a.b) (saved a) (bytes t.mem) := by
    apply timer_spill e.geometry (save_cell e) _ c.bank
    · intro v free
      exact (Quic.StreamAdvance.ARM64.bytes_address _ v).trans
        ((congrArg UInt8.ofBitVec (wr.outside v free)).trans
          (Quic.StreamAdvance.ARM64.bytes_address _ v).symm)
    · intro i hi
      change i < 8 at hi
      have cell := e.geometry.frameSlot (n := 8) (save_position a i)
        (by rw [show Registered.frame os.profile = 128 by cases os <;> rfl]; omega)
        (by decide) (by omega)
      rw [cell.2.1]
      exact Nat.le_add_right _ _
  have frame : Framed a t := h.writes.extend (wr.weaken (fun _ => timer_allowed))
  have passive : SetLossTimer.RFC9002.ARM64.passive t = SetLossTimer.RFC9002.ARM64.passive s :=
    r.abi.2.2.1
  have sp : t.sp = frameBase a.b := by
    rw [r.abi.1]
    change s.sp = _
    rw [h.sp,frame_eq _ os]
    cases os <;> exact BitVec.sub_zero _
  exact ⟨⟨r.pc,r.abi.2.1,frame⟩,sp,spill,
    (congrArg (fun z => z.1.vregs) passive).trans c.vector,
    ⟨(congrArg (fun z => z.2.1) passive).trans c.reserved.1,rfl⟩,
    (congrArg (fun z => z.2.2.2.2.1) passive).trans c.x25,
    (congrArg (fun z => z.2.2.2.2.2.1) passive).trans c.x26,
    (congrArg (fun z => z.2.2.2.2.2.2.1) passive).trans c.x27,
    (congrArg (fun z => z.2.2.2.2.2.2.2.1) passive).trans c.x28⟩

end Quic.OnLossTimer.ARM64
