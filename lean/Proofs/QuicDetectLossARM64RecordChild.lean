import Proofs.QuicRecordAtARM64Baseline
import Proofs.QuicDetectLossLookupAreas
import Expected.QuicDetectLossARM64RecordRaw
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64RecordAdmit
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}


variable {d : Children l} {i : Nat} {item : Expected.Slot}

variable {es : List RecordAt.Registered.TraceEvent}

open Quic.RecordAt.ARM64 (CountedSteps)

private theorem record_step_unique {base : BitVec 64} {s a b : State}
    (first : Arm64.Step (RecordAt.ARM64.program base) s a) (second : Arm64.Step (RecordAt.ARM64.program base) s b) : a = b := by
  have unhooked : (RecordAt.ARM64.program base).externAt? s.pc = none := rfl
  cases first <;> cases second <;> simp_all

private theorem record_counted_unique {base : BitVec 64} {n : Nat} {s a b : State}
    (first : CountedSteps (RecordAt.ARM64.program base) n s a) (second : CountedSteps (RecordAt.ARM64.program base) n s b) : a = b := by
  induction first generalizing b with
  | zero => cases second; rfl
  | next one _ ih =>
    cases second with
    | next other rest =>
      cases record_step_unique one other
      exact ih rest

theorem RecordRun.raw (h : RecordRun l s es t) : recordRaw l s t := ⟨es,h.2⟩

theorem recordRaw_unique {u : State} (left : recordRaw l s t) (right : recordRaw l s u) : t = u := by
  obtain ⟨_,a,b⟩ := left
  obtain ⟨_,c,d⟩ := right
  exact record_counted_unique a c

theorem record_equal (os : OS) : Equal (RecordAt.ARM64.registered (recordOS os)).Requirements := by
  cases os with
  | linux => exact RecordAt.ARM64.linux_equal
  | windows => exact RecordAt.ARM64.windows_equal
  | macos => exact RecordAt.ARM64.macos_equal

theorem RecordStart.total (h : RecordStart a s i) (e : Loaded l a) (z : RecordEnv a d)
    (valid : a.input.x.space ≤ 2) (atSlot : a.input.x.occupied[i]? = some item) :
    ∃ es t, RecordRun (d.load .record) s es t := by
  have entry := h.admit e z valid atSlot
  obtain ⟨t,run⟩ := (record_equal os).terminationAndBounds.1 (recordLoad (d.load .record)) s entry
  exact ⟨_,t,entry,run⟩


end Quic.DetectLoss.Machine.ARM64
