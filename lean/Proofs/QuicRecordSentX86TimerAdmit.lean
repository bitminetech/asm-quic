import Proofs.QuicRecordSentX86TimerDispatch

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


theorem TimerReady.enter_timer (h : TimerReady a s) (e : Loaded load a) :
    SetLossTimer.RFC9002.X86_64.Admitted (timerCall h e) := by
  have layout := timer_geometry e.located e.link e.incoming.1 e.geometry e.input
  have bind := (Framed.text e h.held.frame).binding
  have active := h.timer_entry e e
  rw [← timer_base a] at active
  refine ⟨?_,?_,(h.landing e).2,active,h.timer_read e,h.timer_write e⟩
  · change SetLossTimer.RFC9002.Registered.Geometry (timerLoad os a.calls.timer)
      s.regs.rsp s.regs.rdi s.regs.rsi
    rw [h.sp_eq,h.input,h.output]
    cases os <;> exact layout
  · cases os <;> exact bind

end Quic.RecordSent.X86_64
