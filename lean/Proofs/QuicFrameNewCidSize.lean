import Proofs.QuicFrameNewCidDecode
import Proofs.QuicFrameNewCidSnapshot

namespace Quic.FrameNewCid
open Quic.Baseline
open Quic.FrameStream (sliceLength)
open Quic.Vget (relativeAddress)

variable {f : V3.Bytes} {p : Address} {i stop : Nat}

def lengthAt (f : V3.Bytes) (p : Address) (i : Nat) :=
  (f (relativeAddress p i)).toNat

theorem byte_bound (f : V3.Bytes) (p : Address) (i : Nat) : lengthAt f p i < 256 :=
  BitVec.isLt _

theorem firstByte (cap : stop < 2^64) (hi : i < stop) :
    V3.slice f p i stop =
      UInt8.ofBitVec (f (relativeAddress p i)) :: V3.slice f p (i+1) stop := by
  have L := sliceLength f p i stop cap
  have ok : 0 < (V3.slice f p i stop).length := by omega
  rw [← V3.tail f p i stop 1 cap hi]
  have first : (V3.slice f p i stop)[0] = UInt8.ofBitVec (f (relativeAddress p i)) := by
    simp [V3.slice,Vget.wireBytes,relativeAddress]
  generalize V3.slice f p i stop = xs at *
  cases xs with
  | nil => simp at ok
  | cons x xs => simp at first; rw [first]; rfl

def Fits (seq prior i n stop : Nat) :=
  prior ≤ seq ∧ i < stop ∧ n ≠ 0 ∧ n ≤ 20 ∧ n + 16 ≤ stop - (i + 1)

instance (seq prior i n stop : Nat) : Decidable (Fits seq prior i n stop) := by
  unfold Fits
  infer_instance

def payload (f : V3.Bytes) (p : Address) (i n stop seq prior : Nat) : Header :=
  let bytes := V3.slice f p (i+1) stop
  ⟨seq,prior,bytes.take n,(bytes.drop n).take 16,i + 1 + n + 16⟩

theorem finish_slice (f : V3.Bytes) (p : Address) (seq prior : Nat)
    (cap : stop < 2^64) :
    finish stop seq prior (V3.slice f p i stop) =
      if Fits seq prior i (lengthAt f p i) stop then
        some (payload f p i (lengthAt f p i) stop seq prior) else none := by
  by_cases hi : i < stop
  · rw [firstByte cap hi]
    have L := sliceLength f p (i+1) stop cap
    have eq : (UInt8.ofBitVec (f (relativeAddress p i))).toNat = lengthAt f p i := rfl
    simp only [finish,eq,L,Fits,hi,true_and,Nat.one_le_iff_ne_zero]
    split
    · rename_i h
      have pos : stop - (stop - (i + 1) - (lengthAt f p i + 16)) =
          i + 1 + lengthAt f p i + 16 := by omega
      rw [pos]; rfl
    · rfl
  · have empty : V3.slice f p i stop = [] :=
      List.eq_nil_of_length_eq_zero ((sliceLength _ _ _ _ cap).trans (by omega))
    simp [empty,finish,Fits,hi]

theorem payload_lengths {seq prior n : Nat} (cap : stop < 2^64)
    (h : Fits seq prior i n stop) (f : V3.Bytes) (p : Address) :
    (payload f p i n stop seq prior).cid.length = n ∧
    (payload f p i n stop seq prior).token.length = 16 ∧
    (payload f p i n stop seq prior).next ≤ stop := by
  unfold Fits at h
  simp only [payload,List.length_take,List.length_drop,sliceLength f p (i+1) stop cap]
  omega

end Quic.FrameNewCid
