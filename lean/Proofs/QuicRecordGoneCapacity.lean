import Proofs.QuicRecordGoneOwnership

namespace Quic.RecordGone.Registered
open Quic.HeapAlloc

theorem distinct_size {xs ys : List Nat} (unique : xs.Nodup)
    (sub : ∀ v ∈ xs, v ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨apart,tail⟩ := List.nodup_cons.mp unique
    have hit := sub x List.mem_cons_self
    have fit := ih (ys := ys.erase x) tail (by
      intro v hv
      have ne : v ≠ x := by intro eq;subst v;exact apart hv
      exact (List.mem_erase_of_ne ne).mpr (sub _ (List.mem_cons_of_mem _ hv)))
    rw [List.length_erase_of_mem hit] at fit
    have nz := List.length_pos_of_mem hit
    rw [List.length_cons];omega

theorem chain_size {m : Bytes} {size off : Nat} {h : Heap m size} {xs : List Nat}
    (q : StreamAdvance.Queue h off xs) : xs.length ≤ size := by
  have sub : ∀ v ∈ xs, v ∈ List.range size := by
    intro v hv
    obtain ⟨b,hit⟩ := q.chain.allocated v hv
    obtain ⟨mem,_,rfl⟩ := HeapFree.allocatedBlock_spec hit
    have bound := (HeapFree.block_bounds h mem).2
    rw [List.mem_range,HeapFree.payloadOffset,headerBytes];omega
  simpa using distinct_size q.chain.distinct sub

/-- Off the stream path the unused queue witness need not describe any
    chunks. On a stream path every distinct payload lies within the arena. -/
def boundedAck {m : Bytes} {p : RefAcked.Registered.Buffers}
    (a : RefAcked.Registered.Input m p) :
    { b : RefAcked.Registered.Input m p // b.offsets.length ≤ p.extent } := by
  by_cases fits : a.offsets.length ≤ p.extent
  · exact ⟨a,fits⟩
  refine ⟨{ a with offsets := [], queue := ?_ }, Nat.zero_le _⟩
  exact fun q act => False.elim (fits (chain_size (a.queue q act)))

end Quic.RecordGone.Registered