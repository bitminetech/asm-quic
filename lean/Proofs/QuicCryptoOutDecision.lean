import Proofs.QuicCryptoOutPublic
import Proofs.QuicCryptoOutPayload

namespace Quic.CryptoOut

instance (x : Input) : Decidable x.Enough := by unfold Input.Enough;infer_instance
instance (x : Input) : Decidable x.Proceed := by unfold Input.Proceed;infer_instance

attribute [local irreducible] HeapAlloc.readLE HeapAlloc.select

theorem allocationPointer (x : Input) :
    x.allocation.payload = match (choiceInfo x.arena room).pick with
    | none => 0
    | some (_,_,base) => (choiceInfo x.arena room).start + base + HeapAlloc.headerBytes := by
  unfold Input.allocation HeapAlloc.result choiceInfo
  dsimp only
  cases HeapAlloc.select x.arena (HeapAlloc.readLE x.arena HeapAlloc.heapSizeField 8) room with
  | none => rfl
  | some tuple => obtain ⟨w,k,d⟩ := tuple; rfl

variable {x y : Input}

theorem Public.pointer (h : Public x y) : x.allocation.payload = y.allocation.payload := by
  rw [allocationPointer,allocationPointer,h.choice]

theorem Public.capacity (h : Public x y) : x.Enough ↔ y.Enough := by
  unfold Input.Enough
  rw [h.request,h.used,h.queued]

theorem Public.proceed (h : Public x y) : x.Proceed ↔ y.Proceed := by
  unfold Input.Proceed Input.destination
  rw [h.capacity,h.payload,h.pointer]

theorem Input.noBuffer (missing : x.payload = 0) (fail : x.allocation.payload = 0) :
    ¬ x.Proceed := by
  intro h
  exact h.2 (by rw [Input.destination,if_pos missing,fail])

end Quic.CryptoOut
