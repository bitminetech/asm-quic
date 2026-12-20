import Proofs.QuicStreamOutMoveLoss
import Reference.QuicRangesRemove

namespace Quic.StreamOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes readLE)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid submem)
open Quic.StreamDropRx (readLE_agree readLE_succ readLE_bound)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {p : Profile} {b : Buffers} {orig m s t : Bytes} {q : State}
    {i k n : Nat} {v w : Address} {ls : Losses}

def listBase (b : Buffers) := b.stream+128
def removeBytes (b : Buffers) (m : Bytes) :=
  RangesRemove.byteAfter m (listBase b).toNat 0 4

theorem lowByte (m : Bytes) (v : Address) :
    ((wordAt m v).setWidth 8).toNat = (m v.toNat).toNat := by
  have bound : readLE m v.toNat 8 < 2^64 := readLE_bound _ _ 8
  rw [wordAt,BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound,
    show 8 = 7 + 1 from rfl,readLE_succ]
  change (_ + 256*_) % 256 = _
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (UInt8.toNat_lt _)]

theorem LossImage.bytes (h : LossImage b (wordAt m) ls) :
    (m (listBase b).toNat).toNat = ls.count :=
  (lowByte _ _).symm.trans h.count

theorem removeAt (count : (m (listBase b).toNat).toNat = n)
    (pos : 0 < n) (fit : n ≤ 4) (j : Nat) :
    removeBytes b m j =
      if j = (listBase b).toNat then UInt8.ofNat (n-1)
      else if (listBase b).toNat+8 ≤ j ∧ j < (listBase b).toNat+8+16*(n-1)
        then m (j+16) else m j := by
  simp only [removeBytes,RangesRemove.byteAfter,RangesRemove.count,count,RangesRemove.status,
    if_pos (And.intro fit pos),if_true,RangesRemove.slotAddress,Nat.mul_zero,Nat.add_zero]

theorem removeBelow (count : (m (listBase b).toNat).toNat = n)
    (pos : 0 < n) (fit : n ≤ 4) (low : v.toNat+8 ≤ (listBase b).toNat) :
    wordAt (removeBytes b m) v = wordAt m v := by
  unfold wordAt
  apply congrArg (BitVec.ofNat 64)
  apply readLE_agree
  intro j hj
  rw [removeAt count pos fit,if_neg (by omega),if_neg (by omega)]

theorem deleteWord (count : (m (listBase b).toNat).toNat = n)
    (pos : 0 < n) (fit : n ≤ 4)
    (whereAt : v.toNat = (listBase b).toNat + 8 + 16*i + k)
    (half : k = 0 ∨ k = 8) :
    wordAt (removeBytes b m) v =
      BitVec.ofNat 64 (readLE m (if i+1 < n then v.toNat+16 else v.toNat) 8) := by
  unfold wordAt
  apply congrArg (BitVec.ofNat 64)
  apply readLE_agree
  intro j hj
  rw [removeAt count pos fit,if_neg (by omega)]
  split <;> split <;> first | rfl | omega | (congr 1;omega)

theorem LossImage.delete (h : LossImage b (wordAt m) q.losses) (g : Geometry p b)
    (pos : 0 < q.losses.count) (fit : q.losses.count ≤ 4) :
    LossImage b (wordAt (removeBytes b m)) (deleteHead q).losses := by
  have base : (listBase b).toNat = b.stream.toNat+128 := g.lossBase
  constructor
  · rw [lowByte]
    change (removeBytes b m (listBase b).toNat).toNat = q.losses.count-1
    rw [removeAt h.bytes pos fit,if_pos rfl]
    change (q.losses.count-1) % 256 = _
    rw [Nat.mod_eq_of_lt (by omega)]
  · intro i hi
    have cur := (g.lossPosition hi).1
    rw [deleteWord h.bytes pos fit (i := i) (k := 0) (by omega) (.inl rfl)]
    change _ = (if i+1 < q.losses.count then q.losses.slot (i+1) else q.losses.slot i).first
    split
    · next lt =>
      have j : i+1 < 4 := by omega
      have := (g.lossPosition j).1
      rw [show (rangeAt b i).toNat+16 = (rangeAt b (i+1)).toNat by omega]
      exact h.first _ j
    · exact h.first _ hi
  · intro i hi
    have cur := (g.lossPosition hi).2
    rw [deleteWord h.bytes pos fit (i := i) (k := 8) (by omega) (.inr rfl)]
    change _ = (if i+1 < q.losses.count then q.losses.slot (i+1) else q.losses.slot i).stop
    split
    · next lt =>
      have j : i+1 < 4 := by omega
      have := (g.lossPosition j).2
      rw [show (rangeAt b i+8).toNat+16 = (rangeAt b (i+1)+8).toNat by omega]
      exact h.stop _ j
    · exact h.stop _ hi

theorem DataView.delete (h : DataView p b orig m q) (g : Geometry p b)
    (pos : 0 < q.losses.count) (fit : q.losses.count ≤ 4) :
    DataView p b orig (removeBytes b m) (deleteHead q) := by
  have base : (listBase b).toNat = b.stream.toNat+128 := g.lossBase
  have flags : (b.stream+48).toNat = b.stream.toNat+48 := g.streamWordNat (i := 48) (by decide)
  have sent : (b.stream+104).toNat = b.stream.toNat+104 := g.streamWordNat (i := 104) (by decide)
  have := g.chargeBelow
  refine h.update g ?_ ((removeBelow h.losses.bytes pos fit (by omega)).trans h.flags)
    ((congrArg BitVec.toNat (removeBelow h.losses.bytes pos fit (by omega))).trans h.sent)
    ((congrArg BitVec.toNat (removeBelow h.losses.bytes pos fit (by omega))).trans h.charged)
    (LossImage.delete (q := q) h.losses g pos fit)
  intro v clean
  rw [removeAt h.losses.bytes pos fit]
  split
  · next eq =>
    exfalso
    apply clean ⟨b.stream+128,1⟩ (by simp [Buffers.changed])
    change (listBase b).toNat ≤ v.toNat ∧ v.toNat < (listBase b).toNat+1
    omega
  split
  · next hit =>
    exfalso
    apply clean ⟨b.stream+136,64⟩ (by simp [Buffers.changed])
    change (b.stream+136).toNat ≤ v.toNat ∧ v.toNat < (b.stream+136).toNat+64
    have := g.firstPosition
    omega
  rfl

end Quic.StreamOut.Registered
