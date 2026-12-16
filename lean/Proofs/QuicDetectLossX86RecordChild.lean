import Proofs.QuicRecordAtX86Baseline
import Proofs.QuicDetectLossLookupAreas
import Expected.QuicDetectLossX86RecordRaw
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86RecordAdmit
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


variable {d : Children l} {i : Nat} {item : Expected.Slot}

variable {es : List RecordAt.Registered.TraceEvent}

theorem RecordRun.raw (h : RecordRun l s es t) : recordRaw l s t := ⟨es,h.2⟩

theorem recordRaw_unique {u : Cpu} (left : recordRaw l s t) (right : recordRaw l s u) : t = u := by
  obtain ⟨_,a,b⟩ := left
  obtain ⟨_,c,d⟩ := right
  exact Option.some.inj (a.symm.trans c)

theorem record_equal (os : OS) : Equal (RecordAt.X86_64.registered (recordOS os)).Requirements := by
  cases os with
  | linux => exact RecordAt.X86_64.linux_equal
  | windows => exact RecordAt.X86_64.windows_equal
  | macos => exact RecordAt.X86_64.macos_equal

theorem RecordStart.total (h : RecordStart a s i) (e : Loaded l a) (z : RecordEnv a d)
    (valid : a.input.x.space ≤ 2) (atSlot : a.input.x.occupied[i]? = some item) :
    ∃ es t, RecordRun (d.load .record) s es t := by
  have entry := h.admit e z valid atSlot
  obtain ⟨t,run⟩ := (record_equal os).terminationAndBounds.1 (recordLoad (d.load .record)) s entry
  exact ⟨_,t,entry,run⟩


end Quic.DetectLoss.Machine.X86_64
