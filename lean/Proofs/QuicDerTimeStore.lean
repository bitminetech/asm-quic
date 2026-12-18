import Proofs.QuicDerTimePacked

namespace Quic.DerTime.Registered
open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)

def transfer (m : Bytes) (src dst : Address) (w : Nat) : Bytes :=
  fun j => if dst.toNat ≤ j ∧ j < dst.toNat+w then m (src.toNat+(j-dst.toNat)) else m j

variable {p : Profile} {b : Buffers} {m orig : Bytes} {x : Input} {n i k w : Nat}

def fromField (b : Buffers) (n i k : Nat) := position b n i + BitVec.ofNat 64 k
def toStage (p : Profile) (b : Buffers) (k : Nat) := b.stage p + BitVec.ofNat 64 (8+k)
def move (p : Profile) (b : Buffers) (n i k w : Nat) (m : Bytes) :=
  transfer m (fromField b n i k) (toStage p b k) w

theorem transfer_work (g : Geometry p b) (fit : k+w ≤ 4) :
    ChangedWithin ((b.stage p).toNat + 8 + k) ((b.stage p).toNat + 8 + k + w)
      m (move p b n i k w m) := by
  intro j diff
  unfold move transfer toStage at diff
  rw [g.stageOffset (by omega),←Nat.add_assoc] at diff
  split at diff <;> first | contradiction | assumption

theorem Copied.move (h : Copied p b (piece x n i) k m)
    (g : Geometry p b) (src : Source b orig x) (view : View b m orig)
    (sh : Shape x n) (hi : i < 6) (fit : k+w ≤ Registered.count n i) (pos : 0 < w) :
    Copied p b (piece x n i) (k+w) (Registered.move p b n i k w m) := by
  have small : k+w ≤ 4 := by have := sh.width i; omega
  refine h.extend (transfer_work g small) ?_
  intro j hj hj'
  unfold Registered.move transfer toStage fromField
  rw [g.stageOffset (by omega),←Nat.add_assoc,if_pos (by omega),Nat.add_sub_cancel_left]
  have room := src.fieldInside g sh hi fit pos
  have valid := Quic.StreamFree.Registered.subvalid g.window room
  have off : (position b n i + BitVec.ofNat 64 k + BitVec.ofNat 64 j).toNat =
      (position b n i + BitVec.ofNat 64 k).toNat+j :=
    Quic.HeapAlloc.Registered.offset_nat (r := ⟨_,w⟩) valid (w := 1) hj (by decide)
  rw [←off,BitVec.add_assoc,←BitVec.ofNat_add]
  exact src.atField g view sh hi (by omega)

end Quic.DerTime.Registered
