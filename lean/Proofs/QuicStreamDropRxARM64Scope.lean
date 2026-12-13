import Proofs.QuicStreamDropRxARM64Return
import Proofs.QuicStreamDropRxARM64Detach

namespace Quic.StreamDropRx.ARM64

open Arm64 Quic.Baseline Quic.StreamDropRx.Registered
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapAlloc.Registered (inside_offset)

theorem wrapperInside {os : OS} {p : Buffers} (geo : Geometry os.profile p) (off : Nat)
    (fit : off + 4 ≤ 76) : inside (p.code os.profile) (pcAt p off) 4 :=
  inside_offset geo.codeValid (by change off + 4 ≤ (p.code os.profile).size; rwa [code_size]) (by decide)

theorem plainEvent {os : OS} {p : Buffers} (geo : Geometry os.profile p) (off : Nat)
    (fit : off + 4 ≤ 76) : eventAllowed os.profile p ⟨pcAt p off, 4, []⟩ :=
  ⟨Or.inl (wrapperInside geo off fit), by simp⟩

theorem readEvent {os : OS} {p : Buffers} (geo : Geometry os.profile p) (off : Nat)
    (fit : off + 4 ≤ 76) {v : Address} {n : Nat}
    (data : inside p.stateRegion v n ∨ inside p.offsetRegion v n ∨ inside (p.stackRead os.profile) v n) :
    eventAllowed os.profile p ⟨pcAt p off, 4, [(.read, v, n)]⟩ := by
  refine ⟨Or.inl (wrapperInside geo off fit), ?_⟩
  intro op member
  cases List.mem_singleton.mp member
  exact data

theorem writeEvent {os : OS} {p : Buffers} (geo : Geometry os.profile p) (off : Nat)
    (fit : off + 4 ≤ 76) {v : Address} {n : Nat}
    (data : inside p.stateRegion v n ∨ inside (p.stackWrite os.profile) v n) :
    eventAllowed os.profile p ⟨pcAt p off, 4, [(.write, v, n)]⟩ := by
  refine ⟨Or.inl (wrapperInside geo off fit), ?_⟩
  intro op member
  cases List.mem_singleton.mp member
  exact data

theorem prologue_scope {os : OS} {p : Buffers} (geo : Geometry os.profile p) :
    ∀ e ∈ prologueTrace p, eventAllowed os.profile p e := by
  intro e mem
  have base : inside (p.stackRead os.profile) (frame p) 16 := by
    have fit := stack_inside geo (off := 0) (width := 16) (by decide) (by decide)
    rw [show frame p + BitVec.ofNat 64 0 = frame p from BitVec.add_zero _] at fit
    exact fit
  simp only [prologueTrace, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · apply writeEvent geo 0 (by decide) (Or.inr ?_)
    rwa [stackWrite_arm, ← stackRead_arm]
  · exact plainEvent geo 4 (by decide)
  · exact readEvent geo 8 (by decide) (Or.inr (Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩))
  · exact plainEvent geo 12 (by decide)
  · apply writeEvent geo 16 (by decide) (Or.inr ?_)
    rw [stackWrite_arm, ← stackRead_arm]
    exact stack_inside geo (off := 16) (by decide) (by decide)

theorem test_scope {os : OS} {p : Buffers} (geo : Geometry os.profile p) (stream : Nat)
    (fit : StreamDropRx.headField stream + 8 ≤ p.extent) :
    ∀ e ∈ testTrace p stream, eventAllowed os.profile p e := by
  intro e mem
  simp only [testTrace, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact readEvent geo 20 (by decide) (Or.inr (Or.inr (stack_inside geo (off := 24) (by decide) (by decide))))
  · exact readEvent geo 24 (by decide) (Or.inl (state_inside geo.stateValid fit (by decide)))
  · exact plainEvent geo 28 (by decide)

theorem return_scope {os : OS} {p : Buffers} (geo : Geometry os.profile p) :
    ∀ e ∈ returnTrace p, eventAllowed os.profile p e := by
  intro e mem
  simp only [returnTrace, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact plainEvent geo 64 (by decide)
  · apply readEvent geo 68 (by decide) (Or.inr (Or.inr ?_))
    have fit := stack_inside geo (off := 0) (width := 16) (by decide) (by decide)
    rw [show frame p + BitVec.ofNat 64 0 = frame p from BitVec.add_zero _] at fit
    exact fit
  · exact plainEvent geo 72 (by decide)

theorem read_next_scope {os : OS} {p : Buffers} (geo : Geometry os.profile p) (off : Nat)
    (fit : off + 8 ≤ p.extent) :
    ∀ e ∈ updateReadTrace p off, eventAllowed os.profile p e := by
  intro e mem
  simp only [updateReadTrace, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact readEvent geo 32 (by decide) (Or.inr (Or.inr (stack_inside geo (off := 16) (by decide) (by decide))))
  · exact plainEvent geo 36 (by decide)
  · exact readEvent geo 40 (by decide) (Or.inl (state_inside geo.stateValid fit (by decide)))

theorem store_next_scope {os : OS} {p : Buffers} (geo : Geometry os.profile p) (stream : Nat)
    (fit : StreamDropRx.headField stream + 8 ≤ p.extent) :
    ∀ e ∈ updateStoreTrace p stream, eventAllowed os.profile p e := by
  intro e mem
  simp only [updateStoreTrace, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact writeEvent geo 44 (by decide) (Or.inl (state_inside geo.stateValid fit (by decide)))
  · apply writeEvent geo 48 (by decide) (Or.inr ?_)
    rw [stackWrite_arm, ← stackRead_arm]
    exact stack_inside geo (off := 32) (by decide) (by decide)
  · exact plainEvent geo 52 (by decide)
  · exact plainEvent geo 56 (by decide)

end Quic.StreamDropRx.ARM64
