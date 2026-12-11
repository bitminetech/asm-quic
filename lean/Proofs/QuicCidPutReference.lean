import Expected.QuicCidPutContract
import Proofs.QuicCopyReference

namespace Quic.CidPut

open Quic.Copy (address ByteMemory Copied Inside)
open Quic.Baseline

theorem countByte (count i : Nat) (hcount : count < 2^64) (hi : i < 8) :
    ((BitVec.ofNat 64 count >>> (8 * i)).setWidth 8) =
      ((EthLib.Base.ByteOrder.toLE 8 count)[i]'hi).toBitVec := by
  simp only [EthLib.Base.ByteOrder.toLE, Vector.getElem_ofFn]
  change ((BitVec.ofNat 64 count >>> (8 * i)).setWidth 8) =
    BitVec.ofNat 8 (count >>> (8 * i))
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hcount]

theorem payloadByte (memory : ByteMemory) (src : Address) (n i : Nat) (hi : i < n) :
    ((Quic.Copy.snapshot memory src n)[i]'hi).toBitVec = memory (address src i) := by
  simp [Quic.Copy.snapshot]

theorem addressOf (base : Address) (i j : Nat) :
    address (address base i) j = address base (i + j) := by
  simp [address, BitVec.ofNat_add, BitVec.add_assoc]

theorem countFits {n : Nat} (bound : n ≤ wireLimit) : n < 2^64 := by
  unfold wireLimit at bound
  omega

theorem insideOf {base : Address} {i extent : Nat}
    (valid : base.toNat + extent ≤ 2^64) (hi : i < extent) :
    Inside base extent (address base i) := by
  unfold Inside
  rw [Quic.Copy.address_toNat _ _ (by omega)]
  omega

theorem writtenRecord {before initialized after : ByteMemory} {dst src : Address} {n : Nat}
    (bound : n ≤ wireLimit) (dstFit : dst.toNat + 32 ≤ 2^64)
    (noSource : ∀ i, i < n → initialized (address src i) = before (address src i))
    (lengthStore : ∀ i, i < 8 → initialized (address dst i) =
      (BitVec.ofNat 64 n >>> (8 * i)).setWidth 8)
    (zeros : ∀ i, 8 ≤ i → i < 32 → initialized (address dst i) = 0)
    (unchanged : ∀ a, ¬ Inside dst 32 a → initialized a = before a)
    (copy : Copied initialized after (address dst 8) src n) :
    let cid : ConnectionId := ⟨n, bound, Quic.Copy.snapshot before src n⟩
    (∀ i : Fin 32, after (address dst i.val) = ((reference cid).2[i]).toBitVec) ∧
    ∀ a, ¬ Inside dst 32 a → after a = before a := by
  have nSmall : n ≤ 20 := bound
  have payload : (address dst 8).toNat = dst.toNat + 8 :=
    Quic.Copy.address_toNat _ _ (by omega)
  constructor
  · intro i
    have size := i.isLt
    have atIndex : (address dst i.val).toNat = dst.toNat + i.val :=
      Quic.Copy.address_toNat _ _ (by omega)
    change after (address dst i.val) =
      ((encode ⟨n, bound, Quic.Copy.snapshot before src n⟩)[i.val]'size).toBitVec
    simp only [encode, Vector.getElem_ofFn]
    rw [copy]
    by_cases length : i.val < 8
    · have outside : ¬ Inside (address dst 8) n (address dst i.val) := by
        unfold Inside
        rw [payload, atIndex]
        omega
      rw [if_neg outside, dif_pos length, lengthStore _ length, countByte _ _ (countFits bound) length]
    · rw [dif_neg length]
      by_cases source : i.val - 8 < n
      · have inside : Inside (address dst 8) n (address dst i.val) := by
          unfold Inside
          rw [payload, atIndex]
          omega
        rw [if_pos inside, dif_pos source, payloadByte _ _ _ _ source, atIndex, payload]
        have index : dst.toNat + i.val - (dst.toNat + 8) = i.val - 8 := by omega
        rw [index, noSource _ source]
      · have outside : ¬ Inside (address dst 8) n (address dst i.val) := by
          unfold Inside
          rw [payload, atIndex]
          omega
        rw [if_neg outside, dif_neg source, zeros _ (by omega) size]
        rfl
  · intro a outside
    have unclobbered : ¬ Inside (address dst 8) n a := by
      unfold Inside at *
      rw [payload]
      omega
    rw [copy, if_neg unclobbered, unchanged a outside]

end Quic.CidPut
