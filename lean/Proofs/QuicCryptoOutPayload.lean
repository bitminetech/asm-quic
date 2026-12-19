import Proofs.QuicCryptoOutCapacity
import Proofs.QuicCryptoOutHeap
import Proofs.QuicCryptoOutWords

namespace Quic.CryptoOut
open HeapAlloc (Bytes readLE Heap)
open StreamDropRx (read_write_eq readLE_agree)

theorem stored (m : Bytes) (atByte value : Nat) (fit : value < 2^64) :
    readLE (store m atByte value) atByte 8 = value :=
  (read_write_eq m ⟨atByte,8,value⟩).trans (Nat.mod_eq_of_lt fit)

theorem untouchedWord (m : Bytes) (atByte value q : Nat)
    (apart : atByte+8 ≤ q ∨ q+8 ≤ atByte) :
    readLE (store m atByte value) q 8 = readLE m q 8 := by
  apply readLE_agree
  intro i lt
  unfold store HeapAlloc.Write.apply
  dsimp only
  rw [if_neg (by omega)]

namespace Input

def allocation (x : Input) := HeapAlloc.result x.arena room
def acquired (x : Input) := x.allocation.after x.arena
def reset (x : Input) :=
  store (store (store x.acquired x.request.slot x.allocation.payload) (x.request.slot+8) 0)
    (x.request.slot+16) 0
def prepared (x : Input) := if x.payload = 0 then x.reset else x.arena
def destination (x : Input) := if x.payload = 0 then x.allocation.payload else x.payload
def Proceed (x : Input) := x.Enough ∧ x.destination ≠ 0

variable {x : Input}

theorem exhausted (v : Valid x) (fail : x.allocation.payload = 0) :
    x.acquired = x.arena := by
  cases pick : HeapAlloc.select x.arena (HeapAlloc.blockBytes v.heap.top) room with
  | none =>
    unfold acquired allocation HeapAlloc.result
    rw [v.heap.size,pick];rfl
  | some ch =>
    obtain ⟨a,b,d⟩ := ch
    exact (Nat.ne_of_gt (HeapAlloc.success_fits v.heap pick).1 fail).elim

theorem answer_cases (x : Input) :
    x.answer = if x.used + x.request.count ≤ TlsAppend.capacity ∧ x.queued + x.request.count ≤ room then
    if x.payload = 0 then
      if x.allocation.payload = 0 then (⟨2,x.arena⟩ : Outcome)
      else ⟨0,commit x.reset x.msg x.request x.allocation.payload 0 x.used⟩
    else ⟨0,commit x.arena x.msg x.request x.payload x.queued x.used⟩
    else ⟨1,x.arena⟩ := rfl

theorem failed (h : x.Enough) (empty : x.payload = 0) (fail : x.allocation.payload = 0) :
    x.answer = ⟨2,x.arena⟩ := by
  rw [answer_cases]
  rw [if_pos (x.enough_iff.mp h),if_pos empty,if_pos fail]

theorem accepted (h : x.Proceed) :
    x.answer = ⟨0,commit x.prepared x.msg x.request x.destination x.queued x.used⟩ := by
  rw [answer_cases]
  rw [if_pos (x.enough_iff.mp h.1)]
  by_cases empty : x.payload = 0
  · have nonzero : x.allocation.payload ≠ 0 := by
      have nz := h.2
      rw [destination,if_pos empty] at nz
      exact nz
    simp only [if_pos empty,if_neg nonzero,prepared,destination,queued]
  · simp only [if_neg empty,prepared,destination]

theorem safe (v : Valid x) (h : x.Proceed) : SafePayload v.heap x.request x.destination := by
  by_cases empty : x.payload = 0
  · have nz := h.2
    rw [destination,if_pos empty] at nz ⊢
    exact (onSuccess v.layout nz).1
  · rw [destination,if_neg empty]
    exact reuse v.layout empty

theorem allocationBound (v : Valid x) (sz : x.size ≤ 2^64) :
    x.allocation.payload < 2^64 := by
  by_cases zero : x.allocation.payload = 0
  · rw [zero];decide
  · have hi := (onSuccess v.layout zero).1.bound
    change x.allocation.payload + 4080 ≤ x.size at hi
    omega

theorem preparedFields (v : Valid x) (h : x.Proceed) (sz : x.size ≤ 2^64) :
    readLE x.prepared x.request.slot 8 = x.destination ∧
    readLE x.prepared (x.request.slot+8) 8 = x.queued ∧
    readLE x.prepared x.request.transcript 8 = x.used := by
  by_cases empty : x.payload = 0
  · have nz := h.2
    rw [destination,if_pos empty] at nz
    have unchanged := (onSuccess v.layout nz).2
    have gap := (fields v.layout).2.1
    simp only [prepared,destination,queued,empty,if_true,reset]
    refine ⟨?_,?_,?_⟩
    · rw [untouchedWord _ _ _ _ (.inr (by omega)),untouchedWord _ _ _ _ (.inr (by omega)),
        stored _ _ _ (allocationBound v sz)]
    · rw [untouchedWord _ _ _ _ (.inr (by omega)),stored _ _ _ (by decide)]
    · rw [untouchedWord _ _ _ _ (.inl (by omega)),untouchedWord _ _ _ _ (.inl (by omega)),
        untouchedWord _ _ _ _ (.inl (by omega))]
      apply readLE_agree
      intro j hj
      exact unchanged _ (.inr (by omega))
  · simp only [prepared,destination,queued,if_neg empty]
    exact ⟨rfl,True.intro,rfl⟩

end Input
end Quic.CryptoOut
