import Proofs.QuicOnLossTimerX86DetectRun
import Proofs.QuicDetectLossX86
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.X86_64

open X86
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}


open Quic.DetectLoss.Registered (Ring)
variable {x : DetectLoss.Expected.Input} {r : Ring}

variable {z : DetectEnv a} {b : DetectLoss.Machine.X86_64.Invocation (detectOS os)} {es : DetectLog}

structure Detected (a : Invocation os) (s : Cpu) (r : Ring) (n : Nat) : Prop
    extends Base a s 117 where
  state : s.regs.r15 = a.b.state
  conn : s.regs.rbx = a.b.connection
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
      exact (Quic.StreamAdvance.X86_64.bytes_address _ v).trans
        ((congrArg UInt8.ofBitVec (wr v free)).trans
          (Quic.StreamAdvance.X86_64.bytes_address _ v).symm)
    · intro i hi
      change i < 6 at hi
      have cell := e.geometry.frameSlot (n := 8) (save_position a i)
        (by rw [show Registered.frame os.profile = 120 by cases os <;> rfl]; omega)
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
  have amb := ret.other
  rw [d.context.initial] at amb
  refine ⟨⟨⟨?_,ret.live,frame⟩,?_,spill,amb.trans c.ambient⟩,?_,?_,shape⟩
  · exact pc.trans (by cases os <;> rfl)
  · rw [sp,frame_eq _ os,Buffers.childSP]
    cases os <;> exact BitVec.sub_add_cancel _ _
  · exact (keep .r15 (by simp [Quic.HeapFree.X86_64.preserved])).trans c.state
  · exact (keep .rbx (by simp [Quic.HeapFree.X86_64.preserved])).trans c.conn

end Quic.OnLossTimer.X86_64
