import Proofs.QuicStreamFrame

namespace Quic.StreamFrame

private theorem widthBound {v : UInt64} (h : v.toNat < 2^62) :
    1 ≤ Vlen.width v h ∧ Vlen.width v h ≤ 8 := by
  rw [Vlen.width_cases]
  split <;> first | decide | split <;> first | decide | split <;> decide

theorem overheadBound (q : Request) (h : representable q) :
    5 ≤ overhead q h ∧ overhead q h ≤ 19 := by
  have id := widthBound q.idBound
  have off := widthBound (v := q.offset) (by unfold representable at h; omega)
  unfold overhead
  omega

/-- A nonempty request needs at least one byte beyond the header.
    A FIN alone needs exactly the header. -/
def minimum (q : Request) (h : representable q) :=
  overhead q h + if q.count = 0 then 0 else 1

theorem capacity (q : Request) (md : Nat → StreamRead.Chunk) (payload : Nat → UInt8) :
    (reference q md payload).status = 1 ↔
      admitted q = true ∧ ∃ h : representable q,
        (0 < q.count ∨ q.fin = true) ∧ q.room < minimum q h := by
  unfold reference
  split
  · simp_all [Result.status]
  next gate =>
    have ok : admitted q = true := by simpa using gate
    split
    · rename_i h
      have iff : (q.room < overhead q h ∨ q.room = overhead q h ∧ 0 < q.count) ↔
          q.room < minimum q h := by
        unfold minimum
        split <;> omega
      simp only [ok, true_and, exists_prop_of_true h]
      split
      · simp_all [Result.status]
      next active =>
        have enabled : 0 < q.count ∨ q.fin = true := by
          cases f : q.fin <;> simp [f] at active ⊢ <;> omega
        simp only [enabled,true_and,← iff]
        split
        · simp_all [Result.status]
        · split <;> simp_all [Result.status]
    · simp_all [Result.status]

theorem sufficient (q : Request) (md : Nat → StreamRead.Chunk) (payload : Nat → UInt8)
    (room : 20 ≤ q.room) : (reference q md payload).status ≠ 1 := by
  intro short
  obtain ⟨_,h,_,small⟩ := (capacity q md payload).mp short
  have := (overheadBound q h).2
  unfold minimum at small
  split at small <;> omega

theorem packet_bound {q : Request} {md : Nat → StreamRead.Chunk} {payload : Nat → UInt8}
    {p : Plan} {wire : List UInt8} (ok : reference q md payload = .sent p wire) :
    5 ≤ wire.length ∧ wire.length ≤ 1200 ∧ p.count ≤ 1195 := by
  obtain ⟨_,h,_,_,len,fit,_⟩ := sent ok
  have := q.roomBound
  have := (overheadBound q h).1
  omega

end Quic.StreamFrame
