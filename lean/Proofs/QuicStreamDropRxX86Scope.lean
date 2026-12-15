import Proofs.QuicStreamDropRxX86Calls

namespace Quic.StreamDropRx.X86_64

open X86 Quic.Baseline Quic.StreamDropRx.Registered
open Quic.HeapAlloc (readLE Write Heap Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapAlloc.Registered (offset_in offset_nat)
open Quic.HeapFree.X86_64 (ambient preserved)
open Quic.Put24.Contract (Load)

set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset)
theorem wrapperInside {os : OS} {p : Buffers} (geo : Geometry os.profile p) (off w : Nat)
    (fit : off + w ≤ 75) (pos : 0 < w) : inside (p.code os.profile) (addr p.entry off) w :=
  inside_offset geo.codeValid (by change off + w ≤ (p.code os.profile).size; rwa [code_size]) pos

theorem plainEvent {os : OS} {p : Buffers} (geo : Geometry os.profile p) (off w : Nat)
    (fit : off + w ≤ 75) (pos : 0 < w) : eventAllowed os.profile p ⟨addr p.entry off, w, []⟩ :=
  ⟨Or.inl (wrapperInside geo off w fit pos), by simp⟩

theorem readEvent {os : OS} {p : Buffers} (geo : Geometry os.profile p) (off w : Nat)
    (fit : off + w ≤ 75) (pos : 0 < w) {v : Address} {n : Nat}
    (data : inside p.stateRegion v n ∨ inside p.offsetRegion v n ∨ inside (p.stackRead os.profile) v n) :
    eventAllowed os.profile p ⟨addr p.entry off, w, [(.read, v, n)]⟩ := by
  refine ⟨Or.inl (wrapperInside geo off w fit pos), ?_⟩
  intro op member
  cases List.mem_singleton.mp member
  exact data

theorem writeEvent {os : OS} {p : Buffers} (geo : Geometry os.profile p) (off w : Nat)
    (fit : off + w ≤ 75) (pos : 0 < w) {v : Address} {n : Nat}
    (data : inside p.stateRegion v n ∨ inside (p.stackWrite os.profile) v n) :
    eventAllowed os.profile p ⟨addr p.entry off, w, [(.write, v, n)]⟩ := by
  refine ⟨Or.inl (wrapperInside geo off w fit pos), ?_⟩
  intro op member
  cases List.mem_singleton.mp member
  exact data


theorem writeStack {os : OS} {p : Buffers} (geo : Geometry os.profile p)
    (off : Nat) (fit : off + 8 ≤ 32) :
    inside (p.stackWrite os.profile) (frame p + BitVec.ofNat 64 off) 8 := by
  have v := geo.stackValid
  rw [stackRead_x86] at v
  rw [stackWrite_x86]
  have good : (Region.mk (frame p) 32).Valid := by
    change (frame p).toNat + 40 ≤ 2^64 at v
    change (frame p).toNat + 32 ≤ 2^64
    omega
  exact inside_offset good fit (by decide)

theorem prologue_scope {os : OS} {p : Buffers} (geo : Geometry os.profile p) :
    ∀ e ∈ prologueTrace p, eventAllowed os.profile p e := by
  intro e mem
  simp only [prologueTrace, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · exact plainEvent geo 0 4 (by decide) (by decide)
  · exact readEvent geo 4 3 (by decide) (by decide) (Or.inr (Or.inl ⟨Nat.le_refl _,Nat.le_refl _⟩))
  · exact plainEvent geo 7 3 (by decide) (by decide)
  · exact writeEvent geo 10 4 (by decide) (by decide) (Or.inr (writeStack geo 8 (by decide)))
  · exact writeEvent geo 14 5 (by decide) (by decide) (Or.inr (by
      rw [show workingStack p + 8 = frame p + BitVec.ofNat 64 16 by unfold workingStack; bv_omega]
      exact writeStack geo 16 (by decide)))

theorem test_scope {os : OS} {p : Buffers} (geo : Geometry os.profile p) (stream : Nat)
    (fit : StreamDropRx.headField stream + 8 ≤ p.extent) :
    ∀ e ∈ testTrace p stream, eventAllowed os.profile p e := by
  intro e mem
  simp only [testTrace, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact readEvent geo 19 5 (by decide) (by decide) (Or.inr (Or.inr (by
      rw [show workingStack p + 8 = frame p + BitVec.ofNat 64 16 by unfold workingStack; bv_omega]
      exact stack_inside geo (off := 16) (width := 8) (by decide) (by decide))))
  · exact readEvent geo 24 7 (by decide) (by decide) (Or.inl (state_inside geo.stateValid fit (by decide)))
  · exact plainEvent geo 31 3 (by decide) (by decide)
  · exact plainEvent geo 34 2 (by decide) (by decide)

theorem return_scope {os : OS} {p : Buffers} (geo : Geometry os.profile p) :
    ∀ e ∈ returnTrace p, eventAllowed os.profile p e := by
  intro e mem
  simp only [returnTrace, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact plainEvent geo 68 2 (by decide) (by decide)
  · exact plainEvent geo 70 4 (by decide) (by decide)
  · exact readEvent geo 74 1 (by decide) (by decide) (Or.inr (Or.inr (by
      rw [show p.sp = frame p + BitVec.ofNat 64 32 by unfold frame; bv_omega]
      exact stack_inside geo (off := 32) (width := 8) (by decide) (by decide))))

theorem read_next_scope {os : OS} {p : Buffers} (geo : Geometry os.profile p) (off : Nat)
    (fit : off + 8 ≤ p.extent) :
    ∀ e ∈ updateReadTrace p off, eventAllowed os.profile p e := by
  intro e mem
  simp only [updateReadTrace, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact readEvent geo 36 4 (by decide) (by decide) (Or.inr (Or.inr (stack_inside geo (off := 8) (width := 8) (by decide) (by decide))))
  · exact readEvent geo 40 4 (by decide) (by decide) (Or.inl (state_inside geo.stateValid fit (by decide)))

theorem store_next_scope {os : OS} {p : Buffers} (geo : Geometry os.profile p) (stream : Nat)
    (fit : StreamDropRx.headField stream + 8 ≤ p.extent) :
    ∀ e ∈ updateStoreTrace p stream, eventAllowed os.profile p e := by
  intro e mem
  simp only [updateStoreTrace, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact writeEvent geo 44 7 (by decide) (by decide) (Or.inl (state_inside geo.stateValid fit (by decide)))
  · exact writeEvent geo 51 5 (by decide) (by decide) (Or.inr (writeStack geo 24 (by decide)))
  · exact plainEvent geo 56 5 (by decide) (by decide)
  · exact writeEvent geo 61 5 (by decide) (by decide) (Or.inr (by
      rw [show frame p = frame p + BitVec.ofNat 64 0 by bv_omega]
      exact writeStack geo 0 (by decide)))

end Quic.StreamDropRx.X86_64
