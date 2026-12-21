import Proofs.QuicOnAckARM64TimerFrame
import Proofs.QuicOnAckTimerInputs
import Expected.QuicOnAckARM64TimerEnv
import Expected.QuicOnAckARM64TimerRun

namespace Quic.OnAck.ARM64

open Arm64
open Quic.Baseline Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

open Quic.StreamFree.Registered (readsImage)
open Quic.OnLossTimer.Registered (timer_slot timer_slots publicSlots public_slot_bounds match_public)
open Quic.TPWrite.ARM64 (read_word)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Arm64.State}


open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {u : TimerPlacement a.calls}


open Quic.SetLossTimer (lossTimerOffset)
variable {h : TimerStart a s} {e : Loaded l a} {es : List TimerEvent} {m : Bytes}

theorem TimerResult.view (r : TimerResult h e u m es t) {slots} (v : Installed os.profile a.b m (bytes s.mem) slots) :
    Installed os.profile a.b (rearmed a.b m) (bytes t.mem) slots := by
  let value := (SetLossTimer.RFC9002.reference (timers a.b m)).2
  rcases r.output with ⟨_,_,_,before,stored,outside,_⟩

  apply v.timer (before := bytes before) e.geometry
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
    exact Quic.TPWrite.ARM64.store8_bytes _ _ _ (subvalid e.geometry.state e.geometry.timerWord)


end Quic.OnAck.ARM64
