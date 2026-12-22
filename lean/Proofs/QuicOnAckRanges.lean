import Expected.QuicOnAckRanges
import Proofs.QuicOnAckDecisionReference

namespace Quic.OnAck.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.HeapAlloc.Registered (inside_offset)
open Quic.Put24.Contract (Profile)

variable {p : Profile} {b : Buffers} {q : Request} {m t : Bytes} {i : Nat}
    {r : Range} {rs : List Range} {slots : List (Nat × Address)}

theorem Ranges.count (h : Ranges b q m i rs) : i + rs.length = q.count.toNat := by
  induction h with
  | nil eq => simpa
  | cons _ _ ih => rw [List.length_cons];omega

theorem pairShift (i : Nat) :
    (BitVec.ofNat 64 i <<< 4) = BitVec.ofNat 64 (16*i) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow,Nat.mul_comm 16,BitVec.ofNat_mul]
  rfl

theorem pairHigh (b : Buffers) (i : Nat) :
    pair b i + 8 = b.ranges + BitVec.ofNat 64 (16*i+8) := by
  rw [pair,BitVec.add_assoc,BitVec.ofNat_add];rfl

namespace PairData
variable (h : PairData b m i r) (g : Geometry p b)
include h g

theorem span : inside b.pairs (pair b i) 16 := inside_offset g.pairs h.fit (by decide)

theorem left : inside b.pairs (pair b i) 8 :=
  g.rangeHit (d := 16*i) (by have := h.fit;omega)

theorem right : inside b.pairs (pair b i+8) 8 := by
  rw [pairHigh]
  exact g.rangeHit (d := 16*i+8) (by have := h.fit;omega)

theorem leftAligned : (pair b i).toNat%8 = 0 :=
  g.rangeAligned (d := 16*i) (by have := h.fit;omega) (by omega)

theorem rightAligned : (pair b i+8).toNat%8 = 0 := by
  rw [pairHigh]
  exact g.rangeAligned (d := 16*i+8) (by have := h.fit;omega) (by omega)

theorem installed (bank : Installed p b m t slots) : PairData b t i r := by
  have same := fun x (hit : b.pairs.Contains x) => bank.input g (r := b.pairs) (by simp) hit
  exact ⟨h.fit,by rw [sameWord g.pairs (h.left g) same,h.low],
    by rw [sameWord g.pairs (h.right g) same,h.high]⟩

end PairData

theorem Ranges.installed (h : Ranges b q m i rs) (g : Geometry p b)
    (bank : Installed p b m t slots) : Ranges b q t i rs := by
  induction h with
  | nil eq => exact .nil eq
  | cons head _ ih => exact .cons (head.installed g bank) ih

theorem Ranges.first (h : Ranges b q m 0 (r::rs)) :
    16 ≤ b.rangeExtent ∧ (largest b m).toNat = r.largest := by
  cases h with
  | cons row _ =>
    exact ⟨row.fit,by simpa [largest,pair] using row.high⟩

end Quic.OnAck.Registered
