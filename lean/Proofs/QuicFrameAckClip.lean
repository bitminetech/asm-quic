import Proofs.QuicFrameAckSegment

namespace Quic.FrameAck.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)

variable {b : Buffers} {m : Bytes} {cur last : Address} {wire : Wire}

def clipped (k : ReadKind) (wire : Wire) : Address := BitVec.ofNat 64 (window k wire).length

theorem Segment.clip (seg : Segment b m cur last wire) (k : ReadKind) :
    clipped k wire = if (last-cur).toNat ≤ (BitVec.ofNat 64 (capacity k)).toNat then
      last-cur else BitVec.ofNat 64 (capacity k) := by
  have size := seg.size
  have small : capacity k < 2^64 := by cases k <;> decide
  rw [seg.distance, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small,
    Nat.mod_eq_of_lt (show wire.length < 2^64 by omega)]
  unfold clipped window
  rw [List.length_take]
  split
  · rw [Nat.min_eq_right (by omega)]
  · rw [Nat.min_eq_left (by omega)]

theorem window_pos (k : ReadKind) (h : wire.length ≠ 0) : 0 < (window k wire).length := by
  cases k <;> simp only [window,capacity,List.length_take] <;> omega

end Quic.FrameAck.Registered
