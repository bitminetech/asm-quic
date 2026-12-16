import Proofs.QuicSpaceARM64
import Expected.QuicDiscardSpaceARM64SpaceRaw
import Proofs.QuicDiscardSpaceARM64SpaceAdmit
import Proofs.QuicDiscardSpaceGeometry

namespace Quic.DiscardSpace.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}

variable {d : Children l} {es : List Space.Registered.TraceEvent}

theorem pn_unique {base : Address} {u : State}
    {es fs : List Space.Registered.TraceEvent}
    (left : Rd8.ARM64.Fetched (Space.ARM64.program base) s es t)
    (right : Rd8.ARM64.Fetched (Space.ARM64.program base) s fs u)
    (len : es.length = fs.length) : t = u ∧ es = fs := by
  induction left generalizing fs u with
  | done => cases right <;> simp_all
  | next _ op _ ih =>
    cases right with
    | done => simp at len
    | next _ other tail =>
      cases Option.some.inj (op.symm.trans other)
      obtain ⟨rfl,rfl⟩ := ih tail (Nat.succ.inj len)
      exact ⟨rfl,rfl⟩

theorem SpaceRun.raw (h : SpaceRun l s es t) : spaceRaw l s t := ⟨es,h.2⟩

theorem spaceRaw_unique {u : State} (left : spaceRaw l s t) (right : spaceRaw l s u) : t = u := by
  obtain ⟨_,a,b⟩ := left
  obtain ⟨_,c,d⟩ := right
  exact (pn_unique b d (a.trans c.symm)).1

theorem space_equal (os : OS) : Equal (Space.ARM64.registered (spaceOS os)).Requirements := by
  cases os with
  | linux => exact Space.ARM64.linux_equal
  | windows => exact Space.ARM64.windows_equal
  | macos => exact Space.ARM64.macos_equal

theorem SpaceStart.total (h : SpaceStart a s) (e : Loaded l a) (z : SpaceEnv a d) :
    ∃ es t, SpaceRun (d.load .space) s es t := by
  have entry := h.admit e z
  obtain ⟨t,run⟩ := (space_equal os).terminationAndBounds.1 (spaceLoad (d.load .space)) s entry
  exact ⟨_,t,entry,run⟩

end Quic.DiscardSpace.Machine.ARM64
