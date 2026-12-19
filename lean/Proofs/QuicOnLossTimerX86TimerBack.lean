import Proofs.QuicOnLossTimerX86TimerEffect
import Proofs.QuicOnLossTimerTimerInputs
import Expected.QuicOnLossTimerX86TimerEnv
import Expected.QuicOnLossTimerX86TimerRun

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

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu}


open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {k : ArmSite} {u : TimerPlacement a.calls k}


open Quic.SetLossTimer (lossTimerOffset)
variable {h : TimerStart a k s} {e : Loaded l a} {es : List TimerEvent} {m : Bytes}

structure TimerSaved (a : Invocation os) (s : Cpu) : Prop where
  bank : Saved a (bytes s.mem)
  ambient : Quic.HeapFree.X86_64.ambient s = Quic.HeapFree.X86_64.ambient a.initial

def timerNext (os : OS) (k : ArmSite) := callOffset os.profile k.index + os.profile.callLength

theorem TimerResult.back (r : TimerResult h e u m es t) (c : TimerSaved a s) :
    Base a t (timerNext os k) := by
  have wr := r.frame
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
  have frame : Framed a t := h.writes.extend (wr.weaken (fun _ => timer_allowed))
  have ambient : HeapFree.X86_64.ambient t = HeapFree.X86_64.ambient a.initial := by
    have same : PTOPeriod.X86_64.ambient t = PTOPeriod.X86_64.ambient s := r.abi.2.2.2.2.2.2.2
    simp only [PTOPeriod.X86_64.ambient,Prod.mk.injEq] at same
    refine Eq.trans ?_ c.ambient
    simp only [HeapFree.X86_64.ambient,Prod.mk.injEq]
    exact ⟨same.2.2.2.2.2,same.1,same.2.1,same.2.2.1,same.2.2.2.1,same.2.2.2.2.1⟩
  have sp : t.regs.rsp = frameBase a.b := by
    have eq : t.regs.rsp = s.regs.rsp + 8 := r.abi.2.1
    rw [eq,h.sp,frame_eq _ os]
    unfold Buffers.childSP
    cases os <;> exact BitVec.sub_add_cancel _ _
  exact ⟨⟨r.pc,r.abi.1,frame⟩,sp,spill,ambient⟩

end Quic.OnLossTimer.X86_64
