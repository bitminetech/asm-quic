import Proofs.QuicStreamResetAckedX86Baseline
import Proofs.QuicRefAckedX86MarkEntry
import Proofs.QuicRefAckedGeometry

namespace Quic.RefAcked.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefAcked.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


variable {d : Children l} {es : List StreamResetAcked.Registered.TraceEvent}

theorem MarkRun.raw (h : MarkRun l s es t) : markRaw l s t := ⟨es,h.2⟩

theorem markRaw_unique {u : Cpu} (left : markRaw l s t) (right : markRaw l s u) :
    t = u := by
  obtain ⟨_,a,_⟩ := left
  obtain ⟨_,b,_⟩ := right
  exact Option.some.inj (a.symm.trans b)

theorem mark_equal (os : OS) : Equal (StreamResetAcked.X86_64.registered (markOS os)).Requirements := by
  cases os with
  | linux => exact StreamResetAcked.X86_64.linux_equal
  | windows => exact StreamResetAcked.X86_64.windows_equal
  | macos => exact StreamResetAcked.X86_64.macos_equal

theorem MarkStart.total (h : MarkStart a s) (e : Loaded l a) (z : MarkEnv a d)
    (f : FlagSlot (buffers a) (answer a)) :
    ∃ es t, MarkRun (d.load .reset) s es t := by
  have entry := h.admit e z f
  obtain ⟨t,run⟩ := (mark_equal os).terminationAndBounds.1 (markLoad (d.load .reset)) s entry
  exact ⟨_,t,entry,run⟩

end Quic.RefAcked.X86_64
