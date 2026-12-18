import Proofs.QuicRecordSentTimerEffect
import Proofs.QuicRecordSentX86TimerView

namespace Quic.RecordSent.X86_64

open X86
open Quic.Baseline Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


open Quic.SetLossTimer (lossTimerOffset)
open Quic.HeapAlloc.Registered (offset_nat offset_in inside_offset)
variable {h : TimerReady a s} {e : Loaded load a} {es : List PTOPeriod.Event}


theorem TimerResult.control (r : TimerResult h e es t) (yes : a.x.eliciting) :
    Control a (placed a.b (original a) a.x.after) t := by
  have wr := r.frame
  have spill : Spill (saveBase a.b) (saved a) (bytes t.mem) := by
    apply timer_spill e.geometry (save_cell e) _ h.held.spill
    · intro v free
      exact (Quic.StreamAdvance.X86_64.bytes_address _ v).trans
        ((congrArg UInt8.ofBitVec (wr v free)).trans
          (Quic.StreamAdvance.X86_64.bytes_address _ v).symm)
    · intro i hi
      change i < 4 at hi
      have cell := e.geometry.slot (n := 8) (save_position a i)
        (by rw [show Registered.frame os.profile = 72 by cases os <;> rfl]; omega)
        (by decide) (by omega)
      exact cell.2.1.symm ▸ Nat.le_add_right _ _
  have frame : Framed a t := h.held.frame.extend (wr.weaken (fun _ => timer_allowed))
  have ambient : HeapFree.X86_64.ambient t = HeapFree.X86_64.ambient a.initial := by
    have same : PTOPeriod.X86_64.ambient t = PTOPeriod.X86_64.ambient s := r.abi.2.2.2.2.2.2.2
    simp only [PTOPeriod.X86_64.ambient,Prod.mk.injEq] at same
    refine Eq.trans ?_ h.held.ambient
    simp only [HeapFree.X86_64.ambient,Prod.mk.injEq]
    exact ⟨same.2.2.2.2.2,same.1,same.2.1,same.2.2.1,same.2.2.2.1,same.2.2.2.2.1⟩
  have fixed : (t.regs.r14,t.regs.r15) = (s.regs.r14,s.regs.r15) := r.abi.2.2.2.2.2.2.1
  have sp : t.regs.rsp = frameBase a.b := by
    have eq : t.regs.rsp = s.regs.rsp + 8 := r.abi.2.1
    rw [eq,h.sp]; bv_omega
  exact ⟨frame,r.view yes,spill,r.abi.1,ambient,
    ⟨(congrArg Prod.fst fixed).trans h.held.reserved.1,
      (congrArg Prod.snd fixed).trans h.held.reserved.2⟩,sp,r.abi.2.2.1.trans h.held.state,
      r.abi.2.2.2.1.trans h.held.request,r.abi.2.2.2.2.1.trans h.held.conn⟩

end Quic.RecordSent.X86_64
