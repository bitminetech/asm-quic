import Proofs.QuicDiscardSpaceX86TimerCall
import Proofs.QuicDiscardSpaceGeometry

namespace Quic.DiscardSpace.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapFree.X86_64 (ambient)


variable {d : Children l} {u : TimerPlacement d}

theorem TimerStart.admit_timer (h : TimerStart a s) (e : Loaded l a)
    (img : TimerImage (buffers a) u a.initial.mem.read a.executable)
    (im : readsImage a.initial.mem.read (buffers a).entry (fetchImage os.profile))
    (active : SetLossTimer.RFC9002.X86_64.ExecutionEntry u.load.base s a.readable a.writable a.executable) :
    SetLossTimer.RFC9002.X86_64.Admitted (timerCall h e u) := by
  refine ⟨h.layout e img,h.binding e img im,(h.landing e u).2,?_,h.timer_read e,h.timer_write e⟩
  rw [← timer_base u] at active
  exact active

end Quic.DiscardSpace.Machine.X86_64
