import Proofs.QuicOnAckARM64TimerCall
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



theorem TimerStart.timer_entry_proof (h : TimerStart a s) (e : Loaded l a)
    (img : TimerImage (buffers a) u a.initial.mem.read8 (fun v => a.initial.mem.canExec v 1 = true))
    (im : readsImage a.initial.mem.read8 (buffers a).entry (fetchImage os.profile))
    (active : SetLossTimer.RFC9002.ARM64.TimerExecutionEntry u.load.base s) :
    SetLossTimer.RFC9002.ARM64.Admitted (timerCall h e u) := by
  refine ⟨h.layout e img,h.binding e img im,(h.landing e u).2,?_⟩
  rw [← timer_base u] at active
  exact active


end Quic.OnAck.ARM64
