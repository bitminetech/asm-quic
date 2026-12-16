import Proofs.QuicRefStreamARM64
import Expected.QuicRefAckedARM64FindRaw
import Proofs.QuicRefAckedARM64Context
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




variable {d : Children l} {es : List RefStream.Registered.TraceEvent}

theorem FindRun.raw (h : FindRun l s es t) : findRaw l s t := ⟨es,h.2⟩

theorem findRaw_unique {u : State} (left : findRaw l s t) (right : findRaw l s u) : t = u := by
  obtain ⟨_,a,b⟩ := left
  obtain ⟨_,c,d⟩ := right
  exact (lookup_unique b d (a.trans c.symm)).1

theorem find_equal (os : OS) : Equal (RefStream.ARM64.registered (findOS os)).Requirements := by
  cases os with
  | linux => exact RefStream.ARM64.linux_equal
  | windows => exact RefStream.ARM64.windows_equal
  | macos => exact RefStream.ARM64.macos_equal

theorem FindStart.total (h : FindStart a s) (e : Loaded l a) (z : FindEnv a d) :
    ∃ es t, FindRun (d.load .find) s es t := by
  have entry := h.admit e z
  obtain ⟨t,run⟩ := (find_equal os).terminationAndBounds.1 (findLoad (d.load .find)) s entry
  exact ⟨_,t,entry,run⟩

end Quic.RefAcked.ARM64
