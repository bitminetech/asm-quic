import Proofs.QuicDiscardSpaceTLSWord
import Proofs.QuicDiscardSpacePrepare
import Expected.QuicDiscardSpaceTransfer
import Expected.QuicDiscardSpaceCost

namespace Quic.DiscardSpace.Registered
open Quic.HeapAlloc (Bytes)
open Quic.DropSpaceRecords (decode readWord ring readBound)
open Quic.Put24.Contract (Profile)
variable {m u mem : Bytes} {c n : Nat}

theorem supply (a : Loan m n ⟨c,1⟩) (h : Handoff a.toNode u)
    (p : Buffers) (extent : p.extent = n)
    (same : Same n (stateBytes mem p) u)
    (raw : Same 16 (requestBytes mem p) (Confirm.handshake c)) :
    ∃ i : Input mem p, topology i.heap = topology a.heap ∧
      (∀ pr : Profile, budget pr (stateBytes mem p) (requestBytes mem p) =
        5528 + 128 * (ring m ⟨c,1⟩).count) ∧
      ∀ out, Detailed i (requestBytes mem p) out → AfterDiscard a out ∧ Partition a out := by
  subst n
  obtain ⟨i,heap,geometry,next⟩ := prepare_discard a h same raw
  refine ⟨i,heap,?_,?_⟩
  · intro pr
    unfold budget DropSpaceRecords.stepLimit
    rw [geometry];omega
  · intro out effect
    have shape := next out effect.2
    refine ⟨⟨?_,?_⟩,shape⟩
    case refine_2 =>
      obtain ⟨heap,start,top,_,keep⟩ := shape
      exact ⟨heap,start,top,keep⟩
    have eq := tls_word i effect.1
    have bound : c < 2^64 := by
      have high : p.extent < 2^64 := a.heap.sizeWord ▸ readBound m 0
      have low := a.toNode.range.2
      change c + 2520 ≤ a.heap.start at low
      have := a.heap.containsHeap.2
      omega
    rw [decode_handshake bound raw] at eq
    exact eq.trans ((h.atCall a same).word 2032 (by decide) (by decide))

end Quic.DiscardSpace.Registered
