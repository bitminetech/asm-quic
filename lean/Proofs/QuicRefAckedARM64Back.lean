import Proofs.QuicRefAckedARM64Separate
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




def backTrace (p : Buffers) : List Event := [⟨p.entry+120,4,[]⟩]

theorem back_run (e : Loaded l a) (h : Control a s)
    (pc : AtSite a s (resumeOffset .stream)) :
    let p := buffers a
    ∃ t, Steps p.entry (backTrace p ++ returnTrace p) s t ∧ Returned a t ∧
      arena a t = arena a s := by
  let p := buffers a
  let u := scalar s 30
  have jump : Steps p.entry (backTrace p) s u :=
    scalarStep (s := s) ⟨30,by decide⟩ (h.image e) h.running pc trivial (.stop u)
  have landed : AtSite a u (resumeOffset .reset) := by
    have pos : s.pc = p.entry + 120 := pc
    change s.pc + 16 = p.entry + 136
    rw [pos,BitVec.add_assoc];rfl
  have control : Control a u := ⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩
  obtain ⟨t,tail,abi,mem⟩ := return_run e control landed
  refine ⟨t,jump.append tail,abi,?_⟩
  unfold arena
  rw [mem]
  rfl

end Quic.RefAcked.ARM64
