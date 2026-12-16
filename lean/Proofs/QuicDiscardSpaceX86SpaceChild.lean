import Proofs.QuicSpaceX86
import Expected.QuicDiscardSpaceX86SpaceRaw
import Proofs.QuicDiscardSpaceX86SpaceAdmit
import Proofs.QuicDiscardSpaceGeometry

namespace Quic.DiscardSpace.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapFree.X86_64 (ambient)

variable {d : Children l} {es : List Space.Registered.TraceEvent}

theorem pn_unique {base : Address} {u : Cpu}
    {es fs : List Space.Registered.TraceEvent}
    (left : Space.X86_64.Fetched base s es t)
    (right : Space.X86_64.Fetched base s fs u)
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

theorem spaceRaw_unique {u : Cpu} (left : spaceRaw l s t) (right : spaceRaw l s u) : t = u := by
  obtain ⟨_,a,b⟩ := left
  obtain ⟨_,c,d⟩ := right
  exact (pn_unique b d (a.trans c.symm)).1

theorem space_equal (os : OS) : Equal (Space.X86_64.registered (spaceOS os)).Requirements := by
  cases os with
  | linux => exact Space.X86_64.linux_equal
  | windows => exact Space.X86_64.windows_equal
  | macos => exact Space.X86_64.macos_equal

theorem SpaceStart.total (h : SpaceStart a s) (e : Loaded l a) (z : SpaceEnv a d) :
    ∃ es t, SpaceRun (d.load .space) s es t := by
  have entry := h.admit e z
  obtain ⟨t,run⟩ := (space_equal os).terminationAndBounds.1 (spaceLoad (d.load .space)) s entry
  exact ⟨_,t,entry,run⟩

end Quic.DiscardSpace.Machine.X86_64
