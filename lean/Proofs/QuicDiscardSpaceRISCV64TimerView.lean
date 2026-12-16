import Proofs.QuicDiscardSpaceTimerInputs
import Proofs.QuicDiscardSpaceTimerLayout
import Proofs.QuicDiscardSpaceRISCV64RecordFacts
import Proofs.QuicDiscardSpaceRISCV64TimerStart
import Proofs.QuicDiscardSpaceGeometry

noncomputable section
namespace Quic.DiscardSpace.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


variable {d : Children l} {u : TimerPlacement d}

theorem timer_values (e : Loaded l a) {m : Bytes} (v : View (buffers a) (arena a s) m) :
    SetLossTimer.RFC9002.inputsAt (fun v => mappedBytes (mapping a s) v 8) (connection a) ((buffers a).state + 208) =
      timerInput m (connIndex (bytes a a.initial) (buffers a)) :=
  timer_inputs a.input e.geometry m _ (fun _ _ f => prior_word v e f)

theorem timer_geometry (e : Loaded l a)
    (img : TimerImage (buffers a) u (mappedRead a.physical a.initial) (fun _ => True)) :
    SetLossTimer.RFC9002.Registered.Geometry u.load ((buffers a).childSP .linuxRV)
      (connection a) ((buffers a).state + 208) :=
  a.input.timer_layout e.geometry (e.stackAligned) img

theorem TimerStart.bound (h : TimerStart a s) (e : Loaded l a)
    (img : TimerImage (buffers a) u (mappedRead a.physical a.initial) (fun _ => True))
    (im : readsImage (mappedRead a.physical a.initial) (buffers a).entry (fetchImage .linuxRV)) :
    SetLossTimer.RFC9002.Registered.Binding u.load (mappedRead a.physical s) (fun _ => True) :=
  img.bind e.geometry (bound_calls e d) im (by
      intro v out
      have b := h.writes v out
      rw [bytes_address,bytes_address] at b
      exact congrArg UInt8.toBitVec b) (fun _ h => h)

theorem timer_target (e : Loaded l a) (u : TimerPlacement d) :
    u.load.base = childEntry (buffers a) .timer ∧ u.load.ret = linkPC (buffers a) .timer :=
  ⟨u.entry.trans (destination (bound_calls e d) _),
    u.link.trans (continuation_eq (bound_calls e d) _)⟩

end Quic.DiscardSpace.Machine.RISCV64
