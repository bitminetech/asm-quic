import Proofs.QuicOnAckX86TimerFrame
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

theorem TimerResult.view (r : TimerResult h e u m es t) {slots} (v : Installed os.profile a.b m (bytes s.mem) slots) :
    Installed os.profile a.b (rearmed a.b m) (bytes t.mem) slots := by
  let value := (SetLossTimer.RFC9002.reference (timers a.b m)).2
  rcases r.output with ⟨_,_,before,stored,outside⟩

  apply v.timer (before := bytes before) e.geometry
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
    exact Quic.TPWrite.X86_64.store8_bytes _ _ _ (subvalid e.geometry.state e.geometry.timerWord)


end Quic.OnAck.X86_64
