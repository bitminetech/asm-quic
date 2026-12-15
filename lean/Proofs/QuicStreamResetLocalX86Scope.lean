import Proofs.QuicStreamResetLocalX86Restore
import Proofs.QuicStreamResetLocalGeometry
import Expected.QuicStreamResetLocalX86Entry

namespace Quic.StreamResetLocal.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamResetLocal.Registered

open Quic.HeapAlloc (Heap Write readLE)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)
open Quic.HeapFree.X86_64 (ambient preserved)

set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu} {p : Buffers}

theorem wrapperInside {os : OS} {p : Buffers} (geo : Geometry os.profile p) (off w : Nat)
    (fit : off + w ≤ 69) (pos : 0 < w) : inside (p.code os.profile) (addr p.entry off) w :=
  inside_offset geo.codeValid (by change off + w ≤ (p.code os.profile).size; rwa [code_size]) pos

theorem plainEvent {os : OS} {p : Buffers} (geo : Geometry os.profile p) (off w : Nat)
    (fit : off + w ≤ 69) (pos : 0 < w) : eventAllowed os.profile p ⟨addr p.entry off, w, []⟩ :=
  ⟨wrapperInside geo off w fit pos, by simp⟩

theorem readEvent {os : OS} {p : Buffers} (geo : Geometry os.profile p) (off w : Nat)
    (fit : off + w ≤ 69) (pos : 0 < w) {v : Address} {n : Nat}
    (data : inside p.stateRegion v n ∨ inside p.offsetRegion v n ∨ inside p.errorRegion v n ∨ inside (p.stackRead os.profile) v n) :
    eventAllowed os.profile p ⟨addr p.entry off, w, [(.read, v, n)]⟩ := by
  refine ⟨wrapperInside geo off w fit pos, ?_⟩
  intro op member
  cases List.mem_singleton.mp member
  exact data

theorem writeEvent {os : OS} {p : Buffers} (geo : Geometry os.profile p) (off w : Nat)
    (fit : off + w ≤ 69) (pos : 0 < w) {v : Address} {n : Nat}
    (data : inside p.stateRegion v n ∨ inside p.stackWrite v n) :
    eventAllowed os.profile p ⟨addr p.entry off, w, [(.write, v, n)]⟩ := by
  refine ⟨wrapperInside geo off w fit pos, ?_⟩
  intro op member
  cases List.mem_singleton.mp member
  exact data



theorem decision_scope (geo : Geometry os.profile p) (stream : Nat)
    (codeFit : codeField stream + 8 ≤ p.extent) (flagFit : StreamDrop.flagsField stream + 8 ≤ p.extent) :
    ∀ e ∈ decisionTrace p stream, eventAllowed os.profile p e := by
  intro e mem
  simp only [decisionTrace,recordTrace,prefixTrace, List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact plainEvent geo 0 4 (by decide) (by decide)
  · exact readEvent geo 4 3 (by decide) (by decide) (Or.inr (Or.inl ⟨Nat.le_refl _,Nat.le_refl _⟩))
  · exact plainEvent geo 7 3 (by decide) (by decide)
  · exact readEvent geo 10 3 (by decide) (by decide) (Or.inr (Or.inr (Or.inl ⟨Nat.le_refl _,Nat.le_refl _⟩)))
  · exact writeEvent geo 13 4 (by decide) (by decide) (Or.inl (geo.stateInside codeFit))
  · exact readEvent geo 17 4 (by decide) (by decide) (Or.inl (geo.stateInside flagFit))
  · exact plainEvent geo 21 6 (by decide) (by decide)
  · exact plainEvent geo 27 2 (by decide) (by decide)

theorem update_scope (geo : Geometry os.profile p) (stream : Nat)
    (flagFit : StreamDrop.flagsField stream + 8 ≤ p.extent) (done : Bool) :
    ∀ e ∈ updateTrace p stream done ++ [callEvent p], eventAllowed os.profile p e := by
  intro e mem
  cases done
  · simp only [updateTrace,callEvent,Bool.false_eq_true,if_false, List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact plainEvent geo 29 6 (by decide) (by decide)
    · exact plainEvent geo 35 6 (by decide) (by decide)
    · exact plainEvent geo 41 2 (by decide) (by decide)
    · exact plainEvent geo 43 6 (by decide) (by decide)
    · exact plainEvent geo 49 4 (by decide) (by decide)
    · exact writeEvent geo 53 4 (by decide) (by decide) (Or.inl (geo.stateInside flagFit))
    · exact writeEvent geo 57 5 (by decide) (by decide) (Or.inr ⟨Nat.le_refl _,by change p.frame.toNat + 8 ≤ p.frame.toNat + 16; omega⟩)
  · simp only [updateTrace,callEvent,if_true, List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact plainEvent geo 29 6 (by decide) (by decide)
    · exact plainEvent geo 35 6 (by decide) (by decide)
    · exact plainEvent geo 41 2 (by decide) (by decide)
    · exact plainEvent geo 49 4 (by decide) (by decide)
    · exact writeEvent geo 53 4 (by decide) (by decide) (Or.inl (geo.stateInside flagFit))
    · exact writeEvent geo 57 5 (by decide) (by decide) (Or.inr ⟨Nat.le_refl _,by change p.frame.toNat + 8 ≤ p.frame.toNat + 16; omega⟩)

theorem return_scope (geo : Geometry os.profile p) :
    ∀ e ∈ returnTrace p, eventAllowed os.profile p e := by
  intro e mem
  have retFit : inside (p.stackRead os.profile) p.sp 8 := by
    have bound : 16 + 8 ≤ (p.stackRead os.profile).size := by cases os <;> exact Nat.le_refl 24
    have h := inside_offset geo.stackValid bound (by decide : 0 < 8)
    have eq : (p.stackRead os.profile).base + BitVec.ofNat 64 16 = p.sp := by
      change p.sp - 16 + 16 = p.sp; bv_omega
    rw [eq] at h
    exact h
  simp only [returnTrace, List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact plainEvent geo 62 2 (by decide) (by decide)
  · exact plainEvent geo 64 4 (by decide) (by decide)
  · exact readEvent geo 68 1 (by decide) (by decide) (Or.inr (Or.inr (Or.inr retFit)))

end Quic.StreamResetLocal.X86_64
