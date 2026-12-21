import Proofs.QuicOnAckX86TimerChild
import Proofs.QuicOnAckTimerInputs
import Expected.QuicOnAckX86TimerEnv
import Expected.QuicOnAckX86TimerRun

namespace Quic.OnAck.X86_64

open X86
open Quic.Baseline Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

open Quic.StreamFree.Registered (readsImage)
open Quic.OnLossTimer.Registered (timer_slot timer_slots publicSlots public_slot_bounds match_public)
open Quic.TPWrite.X86_64 (read_word)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu}


open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {u : TimerPlacement a.calls}


open Quic.SetLossTimer (lossTimerOffset)
variable {h : TimerStart a s} {e : Loaded l a} {es : List TimerEvent} {m : Bytes}

theorem TimerResult.frame (r : TimerResult h e u m es t) :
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
    rw [h.conn]
    intro k hk j hj bad
    have zero : k = 0 := by omega
    rw [zero,show v + BitVec.ofNat 64 0 = v from BitVec.add_zero v] at bad
    exact free (.inl (bad.symm ▸ offset_in e.geometry.state e.geometry.timerWord hj))


end Quic.OnAck.X86_64
