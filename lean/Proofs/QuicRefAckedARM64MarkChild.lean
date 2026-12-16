import Proofs.QuicStreamResetAckedARM64Baseline
import Proofs.QuicRefAckedARM64MarkEntry
import Proofs.QuicRefAckedGeometry

namespace Quic.RefAcked.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RefAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}




variable {d : Children l} {es : List StreamResetAcked.Registered.TraceEvent}

private theorem resetStep {base : Address} {u : State}
    (one : Step (StreamResetAcked.ARM64.program base) s t)
    (two : Step (StreamResetAcked.ARM64.program base) s u) : t = u := by
  have unhooked : (StreamResetAcked.ARM64.program base).externAt? s.pc = none := rfl
  cases one <;> cases two <;> simp_all

private theorem resetSteps {base : Address} {u : State} {n : Nat}
    (one : StreamResetAcked.ARM64.CountedSteps (StreamResetAcked.ARM64.program base) n s t)
    (two : StreamResetAcked.ARM64.CountedSteps (StreamResetAcked.ARM64.program base) n s u) : t = u := by
  induction one generalizing u with
  | zero => cases two; rfl
  | next first _ ih =>
    cases two with
    | next other rest =>
      cases resetStep first other
      exact ih rest

theorem MarkRun.raw (h : MarkRun l s es t) : markRaw l s t := ⟨es,h.2⟩

theorem markRaw_unique {u : State} (left : markRaw l s t) (right : markRaw l s u) :
    t = u := by
  obtain ⟨_,a,_⟩ := left
  obtain ⟨_,b,_⟩ := right
  exact resetSteps a b

theorem mark_equal (os : OS) : Equal (StreamResetAcked.ARM64.registered (markOS os)).Requirements := by
  cases os with
  | linux => exact StreamResetAcked.ARM64.linux_equal
  | windows => exact StreamResetAcked.ARM64.windows_equal
  | macos => exact StreamResetAcked.ARM64.macos_equal

theorem MarkStart.total (h : MarkStart a s) (e : Loaded l a) (z : MarkEnv a d)
    (f : FlagSlot (buffers a) (answer a)) :
    ∃ es t, MarkRun (d.load .reset) s es t := by
  have entry := h.admit e z f
  obtain ⟨t,run⟩ := (mark_equal os).terminationAndBounds.1 (markLoad (d.load .reset)) s entry
  exact ⟨_,t,entry,run⟩

end Quic.RefAcked.ARM64
