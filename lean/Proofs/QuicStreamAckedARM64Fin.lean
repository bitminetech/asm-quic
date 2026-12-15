import Proofs.QuicStreamAckedARM64Marked
import Proofs.QuicStreamAckedGeometry

namespace Quic.StreamAcked.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)


theorem branchSafe (g : Geometry os.profile p) :
    ∀ ev ∈ branchTrace p, allowed os.profile p ev := by
  intro ev mem
  simp only [branchTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  subst ev
  apply siteBound g 56 (by decide); simp

theorem markSafe (g : Geometry os.profile p) {k : Nat} (fit : k+352 ≤ p.extent) :
    ∀ ev ∈ markTrace p k, allowed os.profile p ev := by
  intro ev mem
  simp only [markTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · apply siteBound g 60 (by decide); simp
  · apply siteBound g 64 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl (fieldScope g fit 48 8 (by decide) (by decide))
  · apply siteBound g 68 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl (fieldScope g fit 200 8 (by decide) (by decide))
  · apply siteBound g 72 (by decide); simp
  · apply siteBound g 76 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl (fieldScope g fit 200 8 (by decide) (by decide))

def finTrace (p : Buffers) (q : Request) :=
  branchTrace p ++ if q.fin = 0 then [] else markTrace p q.stream

theorem finSafe (g : Geometry os.profile p) {q : Request} (fit : q.stream+352 ≤ p.extent) :
    ∀ ev ∈ finTrace p q, allowed os.profile p ev := by
  intro ev h
  rcases List.mem_append.mp h with first|last
  · exact branchSafe g ev first
  · split at last
    · exact False.elim (List.not_mem_nil last)
    · exact markSafe g fit ev last

theorem fin_run (e : Loaded l a) (h : Tested a s)
    (live : skipped a = false) :
    ∃ t, Steps (buffers a).entry (finTrace (buffers a) (input a)) s t ∧ Marked a t := by
  obtain ⟨u,first,b⟩ := branch_run e h live
  unfold finTrace
  split
  · rename_i no
    rw [List.append_nil]
    exact ⟨u,first,b.no_fin no⟩
  · rename_i yes
    obtain ⟨v,last,r⟩ := mark_run e b yes
    exact ⟨v,first.append last,r⟩

end Quic.StreamAcked.ARM64
