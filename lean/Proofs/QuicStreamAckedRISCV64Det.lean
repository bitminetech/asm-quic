import Expected.QuicStreamAckedRISCV64Execution
import Proofs.QuicStreamAckedLocation
import Proofs.QuicStreamAdvanceRISCV64Unique
import Proofs.QuicStreamAckedRISCV64Complete
import Proofs.QuicStreamAckedGeometry

noncomputable section
namespace Quic.StreamAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

open Quic.RangesAdd (plan wellFormed)
open Quic.StreamAdvance (pending frontier)
variable {d : Children l} {r : Interval} {m : Bytes} {xs : List Interval}

variable {z : Deployment l a} {u : RAMMachine}

theorem wrapper_det {p : Address} {e f : Event} (a : Steps p [e] s t) (b : Steps p [f] s u) : t = u := by
  cases a with
  | wrapper site pc step rest =>
    cases rest
    cases b with
    | wrapper site' pc' step' tail =>
      cases tail
      rw [step] at step'
      cases step'
      rfl

theorem add_det {k : Site} (x : rawAdd a d k s t) (y : rawAdd a d k s u) : t = u := by
  obtain ⟨_,run,done⟩ := x
  obtain ⟨_,other,last⟩ := y
  exact (RangesAdd.Registered.complete_unique (step := insertModel.step (d.load k) (insertCall a s))
    (done := insertModel.complete (d.load k) (insertCall a s))
    RangesAdd.RISCV64.transition_deterministic
    (fun _ h _ _ => RangesAdd.RISCV64.transition_terminal h) run done other last).2

theorem move_det (h : Ready l a z) {b : Bool} (x : rawMove a b s t) (y : rawMove a b s u) :
    t = u := by
  obtain ⟨_,run,done⟩ := x
  obtain ⟨_,other,last⟩ := y
  have e := h.loaded
  have geo := e.geometry.motion e.stackAligned
    (bound_calls e z.children) z.engines b
  exact (StreamAdvance.RISCV64.complete_unique geo run other done last).2

theorem raw_det (h : Ready l a z) (s t u : RAMMachine) (x : stepAt a z.children s t)
    (y : stepAt a z.children s u) : t = u := by
  obtain ⟨k,loc,one⟩ := x
  obtain ⟨j,whereAt,two⟩ := y
  cases (bound_calls h.loaded z.children).location loc whereAt
  cases k with
  | none =>
    obtain ⟨_,run⟩ := one
    obtain ⟨_,other⟩ := two
    exact wrapper_det run other
  | some k =>
    cases k with
    | insert => exact add_det (k := .insert) one two
    | replace => exact add_det (k := .replace) one two
    | drain => exact move_det h (b := true) one two
    | advance => exact move_det h (b := false) one two
    | retry => exact SetLossTimer.RFC9002.First.unique (show rawLoss a s t from one) two

end Quic.StreamAcked.RISCV64
