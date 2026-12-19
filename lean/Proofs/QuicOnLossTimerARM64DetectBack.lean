import Proofs.QuicOnLossTimerARM64DetectRun
import Proofs.QuicDetectLossARM64
import Proofs.QuicOnLossTimerWords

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

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}


open Quic.DetectLoss.Registered (Ring)
variable {x : DetectLoss.Expected.Input} {r : Ring}

variable {z : DetectEnv a} {b : DetectLoss.Machine.ARM64.Invocation (detectOS os)} {es : DetectLog}

structure Detected (a : Invocation os) (s : State) (r : Ring) (n : Nat) : Prop
    extends ReturnFrame a s 128 where
  state : reg s 24 = a.b.state
  conn : reg s 19 = a.b.connection
  shape : RingShape a.b r n (nodeData a.b (bytes s.mem))

theorem Detection.frame (d : Detection z x r s b es t) (e : Loaded load a) :
    MemoryFrame (timerWrite os.profile a.b) s.mem t.mem := by
  have wr := d.completed.abi.writes
  rw [d.context.initial,d.context.storage,detect_profile] at wr
  exact wr.weaken (fun _ => e.geometry.detectMutable)

theorem Detection.back (d : Detection z x r s b es t) (e : Loaded load a)
    (h : DetectStart a q s) (c : DetectSaved a s) (data : LossInput os.profile a.b q x r (original a)) :
    Detected a t r x.occupied.length := by
  have wr := d.frame e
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
  have shape := detectorShape e.geometry h.args data d.effect
  have ret := d.completed.abi
  have pc := ret.pc
  rw [d.context.storage] at pc
  have frame := h.framed.extend (wr.weaken (fun _ => timer_allowed))
  have sp := ret.sp
  have keep := ret.regs
  rw [d.context.initial,h.sp] at sp
  rw [d.context.initial] at keep
  have vec := ret.vec
  rw [d.context.initial] at vec
  refine ⟨⟨⟨?_,ret.live,frame⟩,sp.trans (frame_eq _ os).symm,spill,vec.trans c.vector,
    ⟨(keep 18 (by decide)).trans c.reserved.1,rfl⟩,?_,?_,?_,?_⟩,?_,?_,shape⟩
  · exact pc.trans (by cases os <;> rfl)
  · exact (keep 25 (by decide)).trans c.x25
  · exact (keep 26 (by decide)).trans c.x26
  · exact (keep 27 (by decide)).trans c.x27
  · exact (keep 28 (by decide)).trans c.x28
  · exact (keep 24 (by decide)).trans c.state
  · exact (keep 19 (by decide)).trans c.conn

end Quic.OnLossTimer.ARM64
