import Proofs.QuicDiscardSpaceTimerInputs
import Proofs.QuicDiscardSpaceTimerLayout
import Proofs.QuicDiscardSpaceARM64RecordFacts
import Proofs.QuicDiscardSpaceARM64TimerStart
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

theorem timer_values (e : Loaded l a) {m : Bytes} (v : View (buffers a) (arena a s) m) :
    SetLossTimer.RFC9002.inputsAt s.mem.read64 (connection a) ((buffers a).state + 208) =
      timerInput m (connIndex (bytes a.initial.mem) (buffers a)) :=
  timer_inputs a.input e.geometry m _ (fun _ _ f => prior_word v e f)

theorem timer_geometry (e : Loaded l a)
    (img : TimerImage (buffers a) u a.initial.mem.read8 (fun v => a.initial.mem.canExec v 1 = true)) :
    SetLossTimer.RFC9002.Registered.Geometry u.load ((buffers a).childSP os.profile)
      (connection a) ((buffers a).state + 208) :=
  a.input.timer_layout e.geometry (by cases os <;> exact e.stackAligned) img

theorem TimerStart.bound (h : TimerStart a s) (e : Loaded l a)
    (img : TimerImage (buffers a) u a.initial.mem.read8 (fun v => a.initial.mem.canExec v 1 = true))
    (im : readsImage a.initial.mem.read8 (buffers a).entry (fetchImage os.profile)) :
    SetLossTimer.RFC9002.Registered.Binding u.load s.mem.read8 (fun v => s.mem.canExec v 1 = true) :=
  img.bind e.geometry (bound_calls e d) im h.writes.outside (fun v hv => (h.writes.executable v 1).trans hv)

theorem timer_target (e : Loaded l a) (u : TimerPlacement d) :
    u.load.base = childEntry (buffers a) .timer ∧ u.load.ret = linkPC (buffers a) .timer :=
  ⟨u.entry.trans (destination (bound_calls e d) _),
    u.link.trans (continuation_eq (bound_calls e d) _)⟩

end Quic.DiscardSpace.Machine.ARM64
