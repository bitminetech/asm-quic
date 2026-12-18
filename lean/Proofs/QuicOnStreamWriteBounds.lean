import Expected.QuicOnStreamWriteEntry
import Proofs.QuicHeapAllocReference
import Proofs.QuicOnStreamWriteLookupGeometry

namespace Quic.OnStreamWrite.Registered
open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)

variable {p : Profile} {b : Buffers} {m : Bytes} {x : Input}

theorem Agrees.room (a : Agrees b m x) : 32 ≤ b.eventSize := by
  have := a.valid.payload
  rw [a.size]
  omega

theorem Agrees.lookup (a : Agrees b m x) (g : Geometry p b) :
    Slot.Layout .stream b.state x.table x.streams 352 b.extent := by
  refine ⟨g.stateAlign, g.state, a.valid.aligned, a.valid.fixed, rfl, ?_⟩
  rw [a.extent]
  exact a.valid.table

theorem zero_unchanged (heap : Heap x.arena x.extent) (fail : x.chunk = 0) :
    x.allocation.after x.arena = x.arena := by
  have nil : x.allocation.writes = [] := zero_means_no_writes heap fail
  rw [Result.after, nil]
  rfl

structure Space (x : Input) : Prop where
  aligned : x.chunk % 8 = 0
  fits : x.chunk + 16 + x.count ≤ x.extent
  beyond : x.slot + 352 ≤ x.chunk

set_option maxHeartbeats 550000 in
theorem available (heap : Heap x.arena x.extent) (own : Owner x heap)
    (ok : x.chunk ≠ 0) : Space x := by
  cases sel : select x.arena (blockBytes heap.top) (16 + x.count) with
  | none =>
    apply False.elim
    apply ok
    simp [Input.chunk, Input.allocation, result, heap.size, sel]
  | some tuple =>
    obtain ⟨want, k, d⟩ := tuple
    have fit : x.chunk + (16 + x.count) ≤ x.extent := (success_fits heap sel).2
    obtain ⟨_, _, _, below, eq, used⟩ := selection_bounds sel
    have free : Block.mk d k true ∈ heap.blocks := by
      rw [eq] at used ⊢
      exact (selected_free heap below used).1
    have multiple := (offset_free_bounds heap free).1
    have start := heap.startAligned
    have before : x.slot + 352 ≤ heap.start := own.slot.beforeHeap
    have place : x.chunk = heap.start + d + 16 := by
      simp [Input.chunk, Input.allocation, result, heap.size, sel, heap.startWord, headerBytes]
    exact ⟨by omega, by omega, by omega⟩

/-- The first unsigned comparison is made before adding the count. On the
    other path both the queue length and the allocation size fit in a word. -/
theorem guard (heap : Heap x.arena x.extent) (own : Owner x heap)
    (size : x.eventSize < 2^64) (v : Valid x) :
    (BitVec.ofNat 64 x.count ≤ 0x3fffffffffffffff#64 - BitVec.ofNat 64 x.written ↔
      x.written + x.count < StreamRead.streamLimit) ∧
    (x.written + x.count < StreamRead.streamLimit →
      (BitVec.ofNat 64 x.written - BitVec.ofNat 64 x.base + BitVec.ofNat 64 x.count).toNat =
        x.written - x.base + x.count ∧ 16 + x.count < 2^64) := by
  have written := own.written
  have base := own.base
  have room := v.payload
  unfold StreamRead.streamLimit at *
  have w : (BitVec.ofNat 64 x.written).toNat = x.written := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have a : (BitVec.ofNat 64 x.base).toNat = x.base := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have n : (BitVec.ofNat 64 x.count).toNat = x.count := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have mask : (0x3fffffffffffffff#64).toNat = 2^62 - 1 := rfl
  constructor
  · rw [BitVec.le_def, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, w]; omega), w, n]
    omega
  · intro ok
    rw [BitVec.toNat_add, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, a, w]; omega),
      w, a, n, Nat.mod_eq_of_lt (by omega)]
    omega

end Quic.OnStreamWrite.Registered
