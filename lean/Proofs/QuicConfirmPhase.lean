import Proofs.QuicConfirmFields
import Proofs.QuicConfirmReference
import Proofs.QuicDiscardSpaceWord
import Expected.QuicDiscardSpaceTransfer

namespace Quic.Confirm.Registered
open Quic.HeapAlloc (Bytes Heap)
open Quic.DropSpaceRecords (readWord)
open Quic.DiscardSpace.Registered (AfterDiscard ValidPayload validPayload)
variable {m out : Bytes} {n c : Nat}

theorem confirm_flags (m : Bytes) (c : Nat) :
    StreamLost.writeWord m (c+72) (RangesAdd.readWord m (c+72) ||| 8) = confirm m c := by
  rw [DiscardSpace.Registered.word_bytes,BitVec.toNat_or,StreamAdvance.wordNat]
  rfl

theorem after_tls (a : Client m n c) (effect : AfterDiscard a.toLoan out) :
    ∃ h : Heap out n, h.start = a.heap.start ∧ h.top = a.heap.top ∧
      ValidPayload h (readWord out (c+2032)) ∧
      ∀ off, (∃ b, HeapFree.allocatedBlock h off = some b) ↔
        DiscardSpace.Registered.Retained m ⟨c,1⟩ off ∧
        (∃ b, HeapFree.allocatedBlock a.heap off = some b) := by
  obtain ⟨h,start,top,owns⟩ := effect.ownership
  refine ⟨h,start,top,?_,owns⟩
  rw [effect.tls]
  rcases validPayload a.tls with zero | grant
  · exact .inl zero
  · by_cases zero : readWord m (c+2032) = 0
    · exact .inl zero
    have diff := a.separate zero
    exact .inr ((owns _).mpr ⟨.inr ⟨diff.1,diff.2.1⟩,grant⟩)

end Quic.Confirm.Registered
