import Proofs.QuicStreamAckedX86Marked
import Proofs.QuicStreamAckedGeometry

namespace Quic.StreamAcked.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)


theorem branchSafe (g : Geometry os.profile p) :
    ∀ ev ∈ branchTrace p, allowed os.profile p ev := by
  intro ev mem
  simp only [branchTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · apply siteBound g 48 7 (by decide) (by decide); simp
  · apply siteBound g 55 4 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inl (requestScope g 24 1 (by decide) (by decide)))
  · apply siteBound g 59 2 (by decide) (by decide); simp

theorem markSafe (g : Geometry os.profile p) {k : Nat} (fit : k+352 ≤ p.extent) :
    ∀ ev ∈ markTrace p k, allowed os.profile p ev := by
  intro ev mem
  simp only [markTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · apply siteBound g 61 4 (by decide) (by decide)
    have fit := fieldScope g fit 48 1 (by decide) (by decide)
    simp only [List.forall_mem_cons,accessOK]
    exact ⟨Or.inl fit,Or.inl fit,by simp⟩
  · apply siteBound g 65 4 (by decide) (by decide)
    have fit := fieldScope g fit 207 1 (by decide) (by decide)
    rw [BitVec.add_assoc]
    simp only [List.forall_mem_cons,accessOK]
    exact ⟨Or.inl fit,Or.inl fit,by simp⟩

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

theorem fin_run (e : Loaded l a) (targets : Targets (buffers a)) (h : Tested a s)
    (live : skipped a = false) :
    ∃ t, Steps (buffers a).entry (finTrace (buffers a) (input a)) s t ∧ Marked a t := by
  obtain ⟨u,first,b⟩ := branch_run e targets h live
  unfold finTrace
  split
  · rename_i no
    rw [List.append_nil]
    exact ⟨u,first,b.no_fin no⟩
  · rename_i yes
    obtain ⟨v,last,r⟩ := mark_run e targets b yes
    exact ⟨v,first.append last,r⟩

end Quic.StreamAcked.X86_64
