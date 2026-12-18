import Proofs.QuicRecordSentTimerEffect
import Proofs.QuicRecordSentX86TimerFrame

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


theorem TimerResult.view (r : TimerResult h e es t) (yes : a.x.eliciting) :
    View a.b (bytes t.mem) (placed a.b (original a) a.x.after) := by
  let value := SetLossTimer.RFC9002.choose a.x.timer
  have f := e.input.connField e.geometry (d := 2304) (by decide) (by decide)
  rcases r.output with ⟨_,_,before,stored,outside⟩

  apply timer_view (before := bytes before) e.geometry e.input yes h.held.view
  · intro v free
    change Quic.StreamAdvance.X86_64.bytes before v.toNat = Quic.StreamAdvance.X86_64.bytes s.mem v.toNat
    rw [Quic.StreamAdvance.X86_64.bytes_address,Quic.StreamAdvance.X86_64.bytes_address]
    apply congrArg UInt8.ofBitVec

    apply outside
    change PTOPeriod.apart v 1 (s.regs.rsp - 64) 64
    rw [h.sp_eq]
    intro i hi j hj bad
    rw [show i = 0 by omega,show v + BitVec.ofNat 64 0 = v from BitVec.add_zero v] at bad
    exact free (bad.symm ▸ timer_stack_address e hj)
  · change t.mem = before.writeSize .q (s.regs.rdi + lossTimerOffset) value at stored
    rw [h.input] at stored
    rw [stored]
    exact store8_bytes _ _ _ (f.fit e.geometry)

end Quic.RecordSent.X86_64
