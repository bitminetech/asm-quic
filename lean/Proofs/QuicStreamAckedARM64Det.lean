import Expected.QuicStreamAckedARM64Execution
import Proofs.QuicStreamAckedLocation
import Proofs.QuicStreamAdvanceARM64Unique
import Proofs.QuicStreamAckedARM64Complete
import Proofs.QuicStreamAckedGeometry

namespace Quic.StreamAcked.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

open Quic.RangesAdd (plan wellFormed)
open Quic.StreamAdvance (pending frontier)
variable {d : Children l} {r : Interval} {m : Bytes} {xs : List Interval}

variable {z : Deployment l a} {u : State}

theorem wrapper_det {p : Address} {e f : Event} (a : Steps p [e] s t) (b : Steps p [f] s u) : t = u := by
  cases a with
  | wrapper pc step rest =>
    cases rest
    cases b with
    | wrapper pc' step' tail =>
      cases tail
      have noExtern : (program p).externAt? s.pc = none := rfl
      cases step <;> cases step'
      all_goals simp_all
      all_goals congr

theorem add_det {k : Site} (x : rawAdd d k s t) (y : rawAdd d k s u) : t = u := by
  obtain ⟨_,run,done⟩ := x
  obtain ⟨_,other,last⟩ := y
  exact (RangesAdd.Registered.complete_unique (step := (insertModel os).step (d.load k) s)
    (done := (insertModel os).complete (d.load k) s)
    RangesAdd.ARM64.transition_deterministic
    (fun _ h _ _ op => op.1 h) run done other last).2

theorem move_det (h : Ready l a z) {b : Bool} (x : rawMove a b s t) (y : rawMove a b s u) :
    t = u := by
  obtain ⟨_,run,done⟩ := x
  obtain ⟨_,other,last⟩ := y
  have e := h.loaded
  have geo := e.geometry.motion (by cases os <;> exact e.stackAligned)
    (bound_calls e z.children) z.engines b
  exact (StreamAdvance.ARM64.complete_unique geo run other (Option.some.inj done) (Option.some.inj last)).2

theorem raw_det (h : Ready l a z) (s t u : State) (x : stepAt a z.children s t)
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

end Quic.StreamAcked.ARM64
