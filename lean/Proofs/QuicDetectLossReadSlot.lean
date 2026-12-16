import Proofs.QuicDetectLossSlotFields
import Proofs.QuicRefLostCrypto

namespace Quic.DetectLoss.Registered
open Quic.Baseline (Address)
open Quic.HeapAlloc (Bytes)
open Quic.RangesAdd (readWord)

variable {p : Buffers} {mem m : Bytes} {i : Nat} {item : Expected.Slot} {a : Input mem p}

def infoW (a : Input mem p) (item : Expected.Slot) :=
  readWord (stateBytes mem p) (item.offset+16)

theorem info_dead (a : Input mem p) (valid : a.x.space ≤ 2)
    (atSlot : a.x.occupied[i]? = some item) :
    (infoW a item &&& 0x1000000 = 0) ↔ item.live = none := by
  let word := infoW a item
  have bit : (word >>> 24 &&& 1).toNat = word.toNat / 2^24 % 2 := by
    rw [BitVec.toNat_and,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    change (word.toNat / 2^24) &&& (2^1 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
  have move : (word >>> 24 &&& 1) <<< 24 = word &&& 0x1000000 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [BitVec.getLsbD_shiftLeft,BitVec.getLsbD_and,BitVec.getLsbD_and,
      show (1 : Address) = BitVec.ofNat 64 (2^0) from rfl,
      show (0x1000000 : Address) = BitVec.ofNat 64 (2^24) from rfl,
      BitVec.getLsbD_ofNat,BitVec.getLsbD_ofNat,Nat.testBit_two_pow,Nat.testBit_two_pow]
    by_cases eq : j = 24
    · subst j;simp
    · by_cases small : j < 24
      · simp [small,eq,Ne.symm eq]
      · simp [small,eq,Ne.symm eq,show j-24 ≠ 0 by omega,show 0 ≠ j-24 by omega]
  have data := ((a.occupied valid atSlot).slots atSlot).2
  change word &&& 0x1000000 = 0 ↔ _
  rw [← move]
  unfold slotData at data
  cases live : item.live with
  | none =>
    rw [live] at data
    have flag : RecordGone.flag word.toNat 0 = false := data
    have zero : word >>> 24 &&& 1 = 0 := by
      apply BitVec.eq_of_toNat_eq
      rw [bit]
      change _ = 0
      simp only [RecordGone.flag, Nat.add_zero,beq_eq_false_iff_ne] at flag
      omega
    rw [zero]
    exact iff_of_true (by decide) rfl
  | some packet =>
    rw [live] at data
    have flag : RecordGone.flag word.toNat 0 = true := data.1
    have one : word >>> 24 &&& 1 = 1 := by
      apply BitVec.eq_of_toNat_eq
      rw [bit]
      simpa [RecordGone.flag] using flag
    rw [one]
    exact iff_of_false (by decide) (by simp)

theorem Progress.unchanged (h : Progress p.extent a.c a.x (stateBytes mem p) i m)
    (valid : a.x.space ≤ 2) (atSlot : a.x.occupied[i]? = some item)
    (notLost : retireSlot a.x item = false) (timer : deadline a.x (i+1) = deadline a.x i) :
    Progress p.extent a.c a.x (stateBytes mem p) (i+1) m := by
  refine .keep h atSlot notLost ?_
  rw [timer,← Progress.timer (a := a) h valid,← RecordGone.Registered.sameWrite,RefLost.Registered.restore_sent]
  exact fun _ _ => rfl

theorem dead_result (x : Expected.Input) (atSlot : x.occupied[i]? = some item)
    (dead : item.live = none) :
    retireSlot x item = false ∧ deadline x (i+1) = deadline x i := by
  simp only [deadline,prefixResult_succ x i item atSlot,appendSlotResult,retireSlot,dead]
  cases x.largestAcked <;> exact ⟨rfl,rfl⟩

end Quic.DetectLoss.Registered
