import Reference.QuicVput

namespace Quic.TPInt

open EthLib.Networking.Quic

theorem width_le (value : Varint) : 1 + Varint.tailLength (Varint.minWidth value) ≤ 8 := by
  have width := (Varint.minWidth value).isLt
  have cases : (Varint.minWidth value).val = 0 ∨ (Varint.minWidth value).val = 1 ∨
      (Varint.minWidth value).val = 2 ∨ (Varint.minWidth value).val = 3 := by omega
  rcases cases with h | h | h | h <;> simp [Varint.tailLength, h] <;> decide

theorem encodeList_length (value : Varint) :
    (Varint.encodeList value).length = 1 + Varint.tailLength (Varint.minWidth value) := by
  simp [Varint.encodeList, Varint.encodeWithList, Nat.add_comm]

/-- RFC 9000 §18 transport parameter framing, with the shortest §16 encodings. -/
def encode (id value : Varint) : List UInt8 :=
  let wireValue := Varint.encodeList value
  Varint.encodeList id ++
    Varint.encodeList ⟨wireValue.length, by
      dsimp [wireValue]
      rw [encodeList_length]
      have := width_le value
      omega⟩ ++
    wireValue

/-- Capacity counts only encoded bytes. Status 1 preserves the fixed result record. -/
def result (id value : Varint) (available : UInt64) : Except UInt64 (List UInt8) :=
  let wire := encode id value
  if available.toNat < wire.length then .error 1 else .ok wire

end Quic.TPInt
