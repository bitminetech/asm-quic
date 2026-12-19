import Proofs.QuicOnLossTimerX86TimerCall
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



theorem TimerStart.admit_timer (h : TimerStart a k s) (e : Loaded l a)
    (img : TimerImage (buffers a) u a.initial.mem.read a.executable)
    (im : readsImage a.initial.mem.read (buffers a).entry (fetchImage os.profile))
    (active : SetLossTimer.RFC9002.X86_64.ExecutionEntry u.load.base s a.readable a.writable a.executable) :
    SetLossTimer.RFC9002.X86_64.Admitted (timerCall h e u) := by
  refine ⟨h.layout e img,h.binding e img im,(h.landing e u).2,?_,h.timer_read e,h.timer_write e⟩
  rw [← timer_base u] at active
  exact active


end Quic.OnLossTimer.X86_64
