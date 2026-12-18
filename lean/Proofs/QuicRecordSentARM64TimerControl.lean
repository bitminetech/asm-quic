import Proofs.QuicRecordSentTimerEffect
import Proofs.QuicRecordSentARM64TimerView

namespace Quic.RecordSent.ARM64

open Arm64
open Quic.Baseline Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


open Quic.SetLossTimer (lossTimerOffset)
open Quic.HeapAlloc.Registered (offset_nat offset_in inside_offset)
variable {h : TimerReady a s} {e : Loaded load a} {es : List (Address × List (Address × Nat) × List (Address × Nat))}


theorem TimerResult.control (r : TimerResult h e es t) (yes : a.x.eliciting) :
    Control a (placed a.b (original a) a.x.after) t := by
  have wr := r.frame (h.enter_timer e)
  have spill : Spill (saveBase a.b) (saved a) (bytes t.mem) := by
    apply timer_spill e.geometry (save_cell e) _ h.held.spill
    · intro v free
      exact (Quic.StreamAdvance.ARM64.bytes_address _ v).trans
        ((congrArg UInt8.ofBitVec (wr.outside v free)).trans
          (Quic.StreamAdvance.ARM64.bytes_address _ v).symm)
    · intro i hi
      change i < 8 at hi
      have cell := e.geometry.slot (n := 8) (save_position a i)
        (by rw [show Registered.frame os.profile = 96 by cases os <;> rfl]; omega)
        (by decide) (by omega)
      exact cell.2.1.symm ▸ Nat.le_add_right _ _
  have frame : Framed a t := h.held.frame.extend (wr.weaken (fun _ => timer_allowed))
  have passive : SetLossTimer.RFC9002.ARM64.passive t = SetLossTimer.RFC9002.ARM64.passive s :=
    r.abi.2.2.1
  exact ⟨frame,r.view yes,spill,r.abi.2.1,
    (congrArg (fun z => z.1.vregs) passive).trans h.held.vector,
    (congrArg (fun z => z.1.tpidrEl0) passive).trans h.held.thread,
    (congrArg (fun z => z.1.fpsr) passive).trans h.held.fpsr,
    ⟨(congrArg (fun z => z.2.1) passive).trans h.held.reserved.1,
     (congrArg (fun z => z.2.2.2.2.1) passive).trans h.held.reserved.2.1,
     (congrArg (fun z => z.2.2.2.2.2.1) passive).trans h.held.reserved.2.2.1,
     (congrArg (fun z => z.2.2.2.2.2.2.1) passive).trans h.held.reserved.2.2.2.1,
     (congrArg (fun z => z.2.2.2.2.2.2.2.1) passive).trans h.held.reserved.2.2.2.2.1,
     (congrArg (fun z => z.2.2.2.2.2.2.2.2) passive).trans h.held.reserved.2.2.2.2.2⟩,
    r.abi.1.trans h.held.sp,r.abi.2.2.2.1.trans h.held.state,
    r.abi.2.2.2.2.1.trans h.held.request,r.abi.2.2.2.2.2.1.trans h.held.conn⟩

end Quic.RecordSent.ARM64
