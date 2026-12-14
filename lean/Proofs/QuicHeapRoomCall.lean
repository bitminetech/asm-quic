import Expected.QuicHeapRoomCall

namespace Quic.HeapRoom.Registered

open Quic.Baseline Quic.Put24.Contract

theorem power_bound (order : BitVec 32) (valid : ValidOrder order) :
    16 ≤ 2 ^ order.toNat ∧ 2 ^ order.toNat < 2 ^ 64 := by
  constructor
  · exact Nat.le_trans (by decide : 16 ≤ 2 ^ 6) (Nat.pow_le_pow_right (by decide) valid.1)
  · exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) valid.2) (by decide : 2 ^ 40 < 2 ^ 64)

theorem room_shift (order : BitVec 32) (valid : ValidOrder order) :
    ((1 : Address) <<< order.toNat) - 16 = result order := by
  obtain ⟨low, high⟩ := power_bound order valid
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  change (2 ^ 64 - 16 + (1 * 2 ^ order.toNat) % 2 ^ 64) % 2 ^ 64 =
    (2 ^ order.toNat - 16) % 2 ^ 64
  rw [Nat.one_mul, Nat.mod_eq_of_lt high]
  have h : 2 ^ 64 - 16 + 2 ^ order.toNat = (2 ^ order.toNat - 16) + 2 ^ 64 := by omega
  rw [h, Nat.add_mod_right]

private def validSite (p : Profile) (site : Site) : Bool :=
  directDisplacement p site.call == some (-(Int.ofNat site.offset)) &&
    decodeSetup p site.setup == some ⟨sentOffset, headerBytes, capacityOffset⟩ &&
    decodeResume p site.continuation == some ⟨capacityOffset, 7, site.continuation.length⟩

theorem roster : RosterExpected := by
  intro p site h
  have all : (incoming p).all (validSite p) = true := by
    cases p <;> decide +kernel
  have checked := List.all_eq_true.mp all site h
  simp only [validSite, Bool.and_eq_true, beq_iff_eq] at checked
  exact ⟨checked.1.1, checked.1.2, checked.2⟩

theorem continue_equal : ContinueExpected := by
  intro p load byte executable order output caller orderValue readWord linked value valid
  obtain ⟨entry, orderPtr, out, site, membership, call, _⟩ := linked
  obtain ⟨displacement, setup, resume⟩ := roster p site membership
  refine ⟨site, membership, _, _, call, ?_, setup, resume, ?_, ?_⟩
  · have positive : BitVec.ofInt 64 (Int.ofNat site.offset) = BitVec.ofNat 64 site.offset :=
      BitVec.ofInt_natCast 64 site.offset
    rw [load.callIdentity, load.entryIdentity, call, entry, BitVec.ofInt_neg, positive]
    bv_omega
  · rw [orderPtr, out]
    rfl
  · have capacityBound : room orderValue < 2 ^ 64 := by
      have high := (power_bound orderValue valid).2
      unfold room
      omega
    have recordCount : result orderValue >>> (7 : Nat) =
        BitVec.ofNat 64 (room orderValue / sentRecordBytes) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, result, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt capacityBound, Nat.mod_eq_of_lt]
      · rfl
      · have := Nat.div_le_self (room orderValue) sentRecordBytes
        omega
    change output = caller.connection + BitVec.ofNat 64 capacityOffset at out
    simp only [continueAt, ← out, value, recordCount, BitVec.add_assoc, BitVec.ofNat_add]

end Quic.HeapRoom.Registered
