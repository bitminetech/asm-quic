import Proofs.QuicRefStreamX86
import Expected.QuicRefAckedX86FindRaw
import Proofs.QuicRefAckedX86Context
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


variable {d : Children l} {es : List RefStream.Registered.TraceEvent}

theorem FindRun.raw (h : FindRun l s es t) : findRaw l s t := ⟨es,h.2⟩

theorem findRaw_unique {u : Cpu} (left : findRaw l s t) (right : findRaw l s u) : t = u := by
  obtain ⟨_,a,b⟩ := left
  obtain ⟨_,c,d⟩ := right
  exact (lookup_unique b d (a.trans c.symm)).1

theorem find_equal (os : OS) : Equal (RefStream.X86_64.registered (findOS os)).Requirements := by
  cases os with
  | linux => exact RefStream.X86_64.linux_equal
  | windows => exact RefStream.X86_64.windows_equal
  | macos => exact RefStream.X86_64.macos_equal

theorem FindStart.total (h : FindStart a s) (e : Loaded l a) (z : FindEnv a d) :
    ∃ es t, FindRun (d.load .find) s es t := by
  have entry := h.admit e z
  obtain ⟨t,run⟩ := (find_equal os).terminationAndBounds.1 (findLoad (d.load .find)) s entry
  exact ⟨_,t,entry,run⟩

end Quic.RefAcked.X86_64
