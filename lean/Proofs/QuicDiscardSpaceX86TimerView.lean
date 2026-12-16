import Proofs.QuicDiscardSpaceTimerInputs
import Proofs.QuicDiscardSpaceTimerLayout
import Proofs.QuicDiscardSpaceX86RecordFacts
import Proofs.QuicDiscardSpaceX86TimerStart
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

theorem timer_values (e : Loaded l a) {m : Bytes} (v : View (buffers a) (arena a s) m) :
    SetLossTimer.RFC9002.inputsAt (s.mem.readSize .q) (connection a) ((buffers a).state + 208) =
      timerInput m (connIndex (bytes a.initial.mem) (buffers a)) :=
  timer_inputs a.input e.geometry m _ (fun _ _ f => prior_word v e f)

theorem timer_geometry (e : Loaded l a)
    (img : TimerImage (buffers a) u a.initial.mem.read a.executable) :
    SetLossTimer.RFC9002.Registered.Geometry u.load ((buffers a).childSP os.profile)
      (connection a) ((buffers a).state + 208) :=
  a.input.timer_layout e.geometry (by cases os <;> exact e.stackAligned) img

theorem TimerStart.bound (h : TimerStart a s) (e : Loaded l a)
    (img : TimerImage (buffers a) u a.initial.mem.read a.executable)
    (im : readsImage a.initial.mem.read (buffers a).entry (fetchImage os.profile)) :
    SetLossTimer.RFC9002.Registered.Binding u.load s.mem.read a.executable :=
  img.bind e.geometry (bound_calls e d) im h.writes (fun _ h => h)

theorem timer_target (e : Loaded l a) (u : TimerPlacement d) :
    u.load.base = childEntry (buffers a) .timer ∧ u.load.ret = linkPC (buffers a) .timer :=
  ⟨u.entry.trans (destination (bound_calls e d) _),
    u.link.trans (continuation_eq (bound_calls e d) _)⟩

end Quic.DiscardSpace.Machine.X86_64
