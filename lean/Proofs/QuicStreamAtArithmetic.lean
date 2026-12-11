import Expected.QuicStreamAtContract
import Std.Tactic.BVDecide

namespace Quic.StreamAt.Registered

open Quic.Baseline Quic.Put24.Contract

theorem arithmetic (x : Input) : x.index * 352 + x.table = x.word := by
  apply BitVec.eq_of_toNat_eq
  simp [Input.word, result, slotOffset, stride, BitVec.toNat_add, BitVec.toNat_mul,
    Nat.add_mod_mod, Nat.add_comm]

theorem scaled (i : Address) :
    ((i + ((i + (i <<< (2 : Nat))) <<< (1 : Nat))) <<< (5 : Nat)) = i * 352 := by
  simp only [BitVec.shiftLeft_eq_mul_twoPow]
  change (i + (i + i * 4) * 2) * 32 = i * 352
  have five : i + i * 4 = i * 5 := by
    rw [show (5 : Address) = 1 + 4 by decide, BitVec.mul_add]; simp
  have eleven : i + i * 5 * 2 = i * 11 := by
    rw [BitVec.mul_assoc, show (5 : Address) * 2 = 10 by decide,
      show (11 : Address) = 1 + 10 by decide, BitVec.mul_add]; simp
  rw [five, eleven, BitVec.mul_assoc]
  rfl

/-- A complete slot lies in the table, and the actual pointer addition does
    not wrap even at the last admitted index. -/
theorem slot_fits {table index : Address} (layout : Layout table index) :
    (layout.stateBase + result table index).toNat + stride ≤ layout.stateBase.toNat + layout.heapOffset := by
  have inside : slotOffset table.toNat index.toNat + stride ≤ layout.heapOffset := by
    have h := layout.indexInTable
    have extent := layout.tableExtent
    unfold slotOffset stride at *
    omega
  have extent := layout.stateExtent
  have heap := layout.heapInState
  have strict : layout.stateBase.toNat + slotOffset table.toNat index.toNat < 2 ^ 64 := by
    have : 0 < stride := by decide
    omega
  have noWrap : slotOffset table.toNat index.toNat < 2 ^ 64 := by omega
  simp [result, BitVec.toNat_add, Nat.mod_eq_of_lt noWrap, Nat.mod_eq_of_lt strict]
  omega

end Quic.StreamAt.Registered
