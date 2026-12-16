import Proofs.QuicDiscardSpaceARM64TimerCall
import Proofs.QuicDiscardSpaceGeometry

namespace Quic.DiscardSpace.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 1900000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}


variable {d : Children l} {u : TimerPlacement d}

theorem TimerStart.admit_timer (h : TimerStart a s) (e : Loaded l a)
    (img : TimerImage (buffers a) u a.initial.mem.read8 (fun v => a.initial.mem.canExec v 1 = true))
    (im : readsImage a.initial.mem.read8 (buffers a).entry (fetchImage os.profile))
    (active : SetLossTimer.RFC9002.ARM64.TimerExecutionEntry u.load.base s) :
    SetLossTimer.RFC9002.ARM64.Admitted (timerCall h e u) := by
  refine ⟨h.layout e img,h.binding e img im,(h.landing e u).2,?_⟩
  rw [← timer_base u] at active
  exact active

end Quic.DiscardSpace.Machine.ARM64
