import Proofs.QuicRecordSentARM64TimerData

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


theorem TimerReady.enter_timer (h : TimerReady a s) (e : Loaded load a) :
    SetLossTimer.RFC9002.ARM64.Admitted (timerCall h e) := by
  have layout := timer_geometry e.located e.link e.incoming.1 e.geometry e.input
  have bind := (Framed.text e h.held.frame).binding
  have active := h.timer_entry e e
  rw [← timer_base a] at active
  refine ⟨?_,?_,(h.landing e).2,active⟩
  · change SetLossTimer.RFC9002.Registered.Geometry (timerLoad os a.calls.timer)
      s.sp (PTOPeriod.ARM64.ptr s 0) (PTOPeriod.ARM64.ptr s 1)
    rw [h.sp_eq,h.args.1,h.args.2]
    cases os <;> exact layout
  · cases os <;> exact bind

end Quic.RecordSent.ARM64
