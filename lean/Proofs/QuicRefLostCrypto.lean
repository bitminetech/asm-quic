import Proofs.QuicRefLostFields
import Proofs.QuicRangesAddByteOrder

namespace Quic.RefLost.Registered
open Quic.Baseline Quic.HeapAlloc
open Quic.RangesAdd (readWord ByteMemory littleEndian64 littleEndian_byte)

set_option maxHeartbeats 2200000
set_option maxRecDepth 18000

variable {p : Buffers} {mem : Bytes}

theorem crypto_bounds (i : Nat) :
    RecordGone.spaceOffset i + 384 + 8 ≤ 2520 ∧ RecordGone.spaceOffset i % 8 = 0 := by
  unfold RecordGone.spaceOffset
  split <;> first | decide | (split <;> decide)

theorem Input.space_fields (a : Input mem p) :
    let r := request mem p
    let v := p.state + r.conn + BitVec.ofNat 64 (RecordGone.spaceOffset r.space.toNat)
    Field p v r.spaceBase ∧ Field p (v+384) (r.spaceBase+384) := by
  intro r v
  obtain ⟨room,aligned⟩ := crypto_bounds r.space.toNat
  refine ⟨a.field _ (by omega) aligned,?_⟩
  have sent := a.field (RecordGone.spaceOffset r.space.toNat+384) room (by omega)
  rw [BitVec.ofNat_add,← BitVec.add_assoc,← Nat.add_assoc] at sent
  exact sent

theorem masked_discard (v : Address) :
    (v &&& 4) = if v.getLsbD 2 then 4 else 0 := by
  have bit (i : Nat) : (4#64).getLsbD i = decide (i = 2) := by
    match i with
    | 0 | 1 | 2 => rfl
    | j+3 =>
      rw [BitVec.getLsbD,BitVec.toNat_ofNat]
      simp [Nat.testBit_succ]
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  rw [BitVec.getLsbD_and,show (4 : Address) = 4#64 by rfl,bit]
  by_cases h : i = 2
  · subst i;split <;> simp_all
  · split <;> simp [h,bit]

private theorem read_word_byte (m : ByteMemory) (src k : Nat) (hk : k < 8) :
    (EthLib.Base.ByteOrder.toLE 8 (readWord m src).toNat).getD k 0 = m (src + k) := by
  rw [littleEndian_byte _ _ hk]
  let get := fun i : Fin 8 => (m (src + i.val)).toBitVec
  have word : readWord m src = get 7 ++ get 6 ++ get 5 ++ get 4 ++ get 3 ++ get 2 ++ get 1 ++ get 0 := by
    have h := littleEndian64 get
    simp only [get, UInt8.ofBitVec_toBitVec] at h
    exact h
  rw [word]
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i small
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    repeat' (first | rfl | omega | split)
  all_goals
    simp [get, show (i < 8) = True by simp [small]] <;> congr 2 <;>
      (first | rfl | change _ = i; omega)


theorem restore_sent (m : Bytes) (i : Nat) : StreamLost.writeWord m i (readWord m i) = m := by
  funext j
  unfold StreamLost.writeWord
  split
  · rename_i h
    rw [read_word_byte _ _ _ (by omega),Nat.add_sub_of_le h.1]
  · rfl

end Quic.RefLost.Registered
