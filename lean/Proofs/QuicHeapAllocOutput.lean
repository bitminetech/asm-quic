import Proofs.QuicHeapAllocRegion

namespace Quic.HeapAlloc.Registered
open Quic.Baseline

theorem payload_byte (mem : Bytes) (p : Buffers) {j : Nat} (bound : j < 8) :
    outputBytes mem p (p.payload.toNat + j) =
      (EthLib.Base.ByteOrder.toLE 8 (expected mem p).payload).getD j 0 := by
  unfold outputBytes
  rw [if_pos (by omega), Nat.add_sub_cancel_left]

theorem output_frame (mem : Bytes) (p : Buffers) {a : Nat}
    (framed : ¬ changed p (expected mem p) a) : outputBytes mem p a = mem a := by
  have out : ¬ (p.payload.toNat ≤ a ∧ a < p.payload.toNat + 8) :=
    fun h => framed (Or.inl h)
  unfold outputBytes
  rw [if_neg out]
  split
  · rename_i loc
    have untouched : ∀ w ∈ (expected mem p).writes,
        a - p.state.toNat < w.offset ∨ w.offset + w.width ≤ a - p.state.toNat := by
      intro w has
      apply Classical.byContradiction
      intro hit
      exact framed (Or.inr ⟨w, has, by omega, by omega⟩)
    have bytes := writes_frame (expected mem p).writes (stateBytes mem p) (a - p.state.toNat) untouched
    unfold Result.after stateBytes at *
    rwa [Nat.add_sub_of_le loc.1] at bytes
  · rfl

theorem no_room_bytes {mem : Bytes} {p : Buffers} {text stackBytes : Nat}
    (l : Leases p text stackBytes) (h : Heap (stateBytes mem p) p.extent)
    (empty : (expected mem p).payload = 0) {a : Nat}
    (low : p.state.toNat ≤ a) (high : a < p.state.toNat + p.extent) :
    outputBytes mem p a = mem a := by
  have apart : ¬ (p.payload.toNat ≤ a ∧ a < p.payload.toNat + 8) := by
    intro bytes
    have top : a < 2^64 := by have valid := l.valid p.payloadRegion (by simp); exact Nat.lt_of_lt_of_le bytes.2 valid
    let x := BitVec.ofNat 64 a
    have repr : x.toNat = a := by exact Nat.mod_eq_of_lt top
    exact l.stateApart p.payloadRegion (by simp) x
      (by change p.state.toNat ≤ x.toNat ∧ x.toNat < p.state.toNat + p.extent; rw [repr]; exact ⟨low, high⟩)
      (by change p.payload.toNat ≤ x.toNat ∧ x.toNat < p.payload.toNat + 8; rw [repr]; exact bytes)
  have writes : (expected mem p).writes = [] := zero_means_no_writes h empty
  apply output_frame
  unfold changed
  rw [writes]
  exact fun h => h.elim apart (by simp)

end Quic.HeapAlloc.Registered
