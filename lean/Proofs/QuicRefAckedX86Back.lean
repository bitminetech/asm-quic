import Proofs.QuicRefAckedX86Separate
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


def backTrace (p : Buffers) : List Event := [⟨addr p.entry 101,2,[]⟩]

theorem back_run (e : Loaded l a) (targets : Targets (buffers a)) (h : Control a s)
    (pc : AtSite a s (resumeOffset .stream)) :
    let p := buffers a
    ∃ t, Steps p.entry (backTrace p ++ returnTrace p) s t ∧ Returned a t ∧
      arena a t = arena a s := by
  let p := buffers a
  let u := scalar p.entry s 101
  have jump : Steps p.entry (backTrace p) s u :=
    scalarStep (s := s) 101 (by decide) (h.image e) pc h.running (canonical_code e)
      targets.lookup targets.stream targets.reset (by intro bad;contradiction) (.stop u)
  have landed : AtSite a u (resumeOffset .reset) := rfl
  have control : Control a u := ⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩
  obtain ⟨t,tail,abi,mem⟩ := return_run e targets control landed
  refine ⟨t,jump.append tail,abi,?_⟩
  unfold arena
  rw [mem]
  rfl

end Quic.RefAcked.X86_64
