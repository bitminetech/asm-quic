import Proofs.QuicRecordSentTimerEffect
import Proofs.QuicRecordSentX86TimerRun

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

theorem TimerResult.frame (r : TimerResult h e es t) :
    MemoryFrame (timerWrite os.profile a.b) s.mem t.mem := by
  intro v free
  apply r.output.2.1
  · change PTOPeriod.apart v 1 (s.regs.rsp - 64) 64
    rw [h.sp_eq]
    intro k hk j hj bad
    have zero : k = 0 := by omega
    rw [zero,show v + BitVec.ofNat 64 0 = v from BitVec.add_zero v] at bad
    exact free (.inr (bad.symm ▸ timer_stack_address e hj))
  · change PTOPeriod.apart v 1 (s.regs.rdi + lossTimerOffset) 8
    rw [h.input]
    intro k hk j hj bad
    have zero : k = 0 := by omega
    rw [zero,show v + BitVec.ofNat 64 0 = v from BitVec.add_zero v] at bad
    have f := e.input.connField e.geometry (d := 2304) (by decide) (by decide)
    exact free (.inl (bad.symm ▸ offset_in e.geometry.state (f.hit) hj))

end Quic.RecordSent.X86_64
