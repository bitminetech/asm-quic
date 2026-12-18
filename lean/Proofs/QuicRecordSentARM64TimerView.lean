import Proofs.QuicRecordSentTimerEffect
import Proofs.QuicRecordSentARM64TimerFrame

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


theorem TimerResult.view (r : TimerResult h e es t) (yes : a.x.eliciting) :
    View a.b (bytes t.mem) (placed a.b (original a) a.x.after) := by
  let value := SetLossTimer.RFC9002.choose a.x.timer
  have f := e.input.connField e.geometry (d := 2304) (by decide) (by decide)
  rcases r.output with ⟨_,_,_,before,stored,outside,_⟩

  apply timer_view (before := bytes before) e.geometry e.input yes h.held.view
  · intro v free
    change Quic.StreamAdvance.ARM64.bytes before v.toNat = Quic.StreamAdvance.ARM64.bytes s.mem v.toNat
    rw [Quic.StreamAdvance.ARM64.bytes_address,Quic.StreamAdvance.ARM64.bytes_address]
    apply congrArg UInt8.ofBitVec

    have eq : before.cells v = s.mem.cells v := by
      apply outside
      change ∀ j < 80, v ≠ SetLossTimer.RFC9002.ARM64.frame s + BitVec.ofNat 64 j
      rw [h.frame_eq]
      exact fun j hj bad => free (bad.symm ▸ timer_stack_address e hj)
    unfold Memory.read8
    rw [eq]
  · change t.mem = before.write64 (PTOPeriod.ARM64.ptr s 0 + lossTimerOffset) value at stored
    rw [h.args.1] at stored
    rw [stored]
    exact store8_bytes _ _ _ (f.fit e.geometry)

end Quic.RecordSent.ARM64
