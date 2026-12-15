import Proofs.QuicStreamAdvanceChunk
import Proofs.QuicStreamAdvanceTotal

namespace Quic.StreamAdvance.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes Heap Write readLE)
open Quic.RangesAdd (readWord)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset)
open Quic.Put24.Contract (Profile)

variable {p : Buffers} {profile : Profile} {m t : Bytes} {k off : Nat}

theorem nextLink {n : Nat} {h : Heap m n} {rest : List Nat}
    (q : Queue h k (off::rest)) :
    readLE ((advanceBase k (boundary k m off)).apply m) off 8 = first rest ∧
    first rest < 2^64 ∧ (first rest = 0 ↔ rest.isEmpty = true) := by
  have edit : Edit k m ((advanceBase k (boundary k m off)).apply m) := by
    intro i hi
    unfold streamBytes at hi
    simp only [advanceBase,baseField,Write.apply]
    rw [if_neg (by omega)]
  have step : readLE m off 8 = first rest := (StreamDrop.chain_cons_head q.chain).2
  have kept : readLE ((advanceBase k (boundary k m off)).apply m) off 8 = readLE m off 8 :=
    edit.payload q.slot (q.chain.allocated off (by simp)) 0
  refine ⟨kept.trans step,step ▸ StreamDrop.readLE_bound _ _ _,?_⟩
  cases rest with
  | nil => exact iff_of_true rfl rfl
  | cons x xs =>
    have pos := (StreamDrop.chain_payload_bounds q.chain (off := x) (by simp)).1
    change (x = 0 ↔ false = true)
    simp [Nat.ne_of_gt pos]

theorem realZero {n : Nat} (bound : n < 2^64) : BitVec.ofNat 64 n = 0 ↔ n = 0 := by
  rw [BitVec.toNat_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound];rfl

end Quic.StreamAdvance.Registered
