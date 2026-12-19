import Proofs.QuicOnLossTimerARM64TimerFrame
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

theorem TimerResult.view (r : TimerResult h e u m es t) (v : View a.b (bytes s.mem) m) :
    View a.b (bytes t.mem) (rearmed a.b m) := by
  let value := (SetLossTimer.RFC9002.reference (timers a.b m)).2
  rcases r.output with ⟨_,_,_,before,stored,outside,_⟩

  apply timer_view (before := bytes before) e.geometry v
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
    exact store8_bytes _ _ _ (subvalid e.geometry.state e.geometry.timerWord)


end Quic.OnLossTimer.ARM64
