import Expected.QuicConnAtContract
import Std.Tactic.BVDecide

namespace Quic.ConnAt.Registered

open Quic.Baseline Quic.Put24.Contract

theorem arithmetic (x : Input) : x.index * 2520 + x.table = x.word := by
  apply BitVec.eq_of_toNat_eq
  simp [Input.word, result, slotOffset, stride, BitVec.toNat_add, BitVec.toNat_mul,
    Nat.add_mod_mod, Nat.add_comm]

theorem scaleAndShift (index : Address) : ((index * 315) <<< (3 : Nat)) = index * 2520 := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.mul_assoc]
  rfl

/-- A complete slot lies in the table, and the actual pointer addition does
    not wrap even at the last admitted index. -/
theorem slot_fits {table index : Address} (layout : Layout table index) :
    (layout.stateBase + result table index).toNat + stride ≤ layout.stateBase.toNat + layout.streamOffset := by
  have inside : slotOffset table.toNat index.toNat + stride ≤ layout.streamOffset := by
    have h := layout.indexInTable
    have extent := layout.tableExtent
    unfold slotOffset stride at *
    omega
  have extent := layout.stateExtent
  have heap := layout.streamInState
  have strict : layout.stateBase.toNat + slotOffset table.toNat index.toNat < 2 ^ 64 := by
    have : 0 < stride := by decide
    omega
  have noWrap : slotOffset table.toNat index.toNat < 2 ^ 64 := by omega
  simp [result, BitVec.toNat_add, Nat.mod_eq_of_lt noWrap, Nat.mod_eq_of_lt strict]
  omega

end Quic.ConnAt.Registered
