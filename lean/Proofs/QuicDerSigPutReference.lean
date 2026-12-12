import Expected.QuicDerSigPutBaseline
import Proofs.QuicDerIntPutBaseline

namespace Quic.DerSigPut

open Quic.DerIntPut (reference_split)

theorem reference_pair (src : List UInt8) :
    reference src =
      let integers := Quic.DerIntPut.reference (src.take 32) ++
        Quic.DerIntPut.reference (src.drop 32)
      [0x30, UInt8.ofNat integers.length] ++ integers := by
  simp [reference, Quic.DerIntPut.reference, EthLib.Serialization.Der.encodeEcdsaSignature]

theorem scalar_size {src : List UInt8} (length : src.length = 32) :
    (Quic.DerIntPut.reference src).length = (scalarControl src).bytes ∧
      3 ≤ (scalarControl src).bytes ∧ (scalarControl src).bytes ≤ 35 := by
  obtain ⟨skip, kept, encoded⟩ := reference_split length
  simp only [ScalarControl.bytes, scalarControl]
  rw [encoded]
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate, kept]
  split <;> omega

theorem reference_size {src : List UInt8} (length : src.length = 64) :
    8 ≤ (reference src).length ∧ (reference src).length ≤ 72 := by
  have left : (src.take 32).length = 32 := by simp [length]
  have right : (src.drop 32).length = 32 := by simp [length]
  obtain ⟨_, rl, ru⟩ := scalar_size left
  obtain ⟨_, sl, su⟩ := scalar_size right
  rw [reference_pair]
  simp only [List.length_append, List.length_cons, List.length_nil]
  rw [(scalar_size left).1, (scalar_size right).1]
  omega

open Quic.Baseline (Address)
open Quic.DerIntPut (address address_add slice length_slice slice_ext)

theorem sliceAppend (read : Address → BitVec 8) (p : Address) (i j : Nat) :
    slice read p (i + j) = slice read p i ++ slice read (address p i) j := by
  induction i generalizing p with
  | zero => simp [slice, Quic.DerIntPut.address_zero]
  | succ i ih =>
    rw [show i + 1 + j = i + j + 1 by omega]
    change UInt8.ofBitVec (read p) :: slice read (p + 1) (i + j) =
      UInt8.ofBitVec (read p) :: (slice read (p + 1) i ++ slice read (address p (i + 1)) j)
    rw [ih, show p + 1 = address p 1 from rfl, address_add, Nat.add_comm 1]

theorem referenceMemory (read : Address → BitVec 8) (p : Address) :
    reference (slice read p 64) =
      let r := Quic.DerIntPut.reference (slice read p 32)
      let s := Quic.DerIntPut.reference (slice read (address p 32) 32)
      [0x30, UInt8.ofNat (r.length + s.length)] ++ r ++ s := by
  have split : slice read p 64 = slice read p 32 ++ slice read (address p 32) 32 :=
    sliceAppend read p 32 32
  rw [reference_pair, split]
  have take (xs ys : List UInt8) (n : Nat) (len : n = xs.length) :
      (xs ++ ys).take n = xs := by subst n; simp
  have drop (xs ys : List UInt8) (n : Nat) (len : n = xs.length) :
      (xs ++ ys).drop n = ys := by subst n; simp
  rw [take _ _ _ (length_slice read p 32).symm, drop _ _ _ (length_slice read p 32).symm]
  simp only [List.length_append, List.append_assoc]

theorem encodeFromParts (before after : Address → BitVec 8) (src dst : Address)
    (tag : after dst = 0x30)
    (length : after (address dst 1) = BitVec.ofNat 8
      ((Quic.DerIntPut.reference (slice before src 32)).length +
        (Quic.DerIntPut.reference (slice before (address src 32) 32)).length))
    (r : slice after (address dst 2) (Quic.DerIntPut.reference (slice before src 32)).length =
      Quic.DerIntPut.reference (slice before src 32))
    (s : slice after (address dst (2 + (Quic.DerIntPut.reference (slice before src 32)).length))
      (Quic.DerIntPut.reference (slice before (address src 32) 32)).length =
        Quic.DerIntPut.reference (slice before (address src 32) 32)) :
    slice after dst (reference (slice before src 64)).length = reference (slice before src 64) := by
  rw [referenceMemory]
  dsimp only
  simp only [List.length_append, List.length_cons, List.length_nil]
  rw [sliceAppend, sliceAppend after dst 2 _, r, s]
  change [UInt8.ofBitVec (after dst), UInt8.ofBitVec (after (address dst 1))] ++ _ ++ _ = _
  rw [tag, length]
  rfl

end Quic.DerSigPut
