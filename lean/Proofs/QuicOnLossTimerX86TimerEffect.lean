import Proofs.QuicOnLossTimerX86TimerFrame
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

theorem TimerResult.view (r : TimerResult h e u m es t) (v : View a.b (bytes s.mem) m) :
    View a.b (bytes t.mem) (rearmed a.b m) := by
  let value := (SetLossTimer.RFC9002.reference (timers a.b m)).2
  rcases r.output with ⟨_,_,before,stored,outside⟩

  apply timer_view (before := bytes before) e.geometry v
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
    rw [h.conn] at stored
    rw [stored]
    exact store8_bytes _ _ _ (subvalid e.geometry.state e.geometry.timerWord)


end Quic.OnLossTimer.X86_64
