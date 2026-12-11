import Expected.QuicTPIntReference

namespace Quic.TPInt

open EthLib.Networking.Quic

theorem reference_equal : ReferenceExpected := by
  intro id value available validID validValue
  dsimp only
  let v : Varint := ⟨value.toNat, validValue⟩
  let ident : Varint := ⟨id.toNat, validID⟩
  have lengthValue : (Quic.Vput.encode value validValue).length =
      Quic.Vlen.width value validValue := encodeList_length v
  have lengthID : (Quic.Vput.encode id validID).length =
      Quic.Vlen.width id validID := encodeList_length ident
  have valueMin : 1 ≤ Quic.Vlen.width value validValue := by
    unfold Quic.Vlen.width
    omega
  have idMin : 1 ≤ Quic.Vlen.width id validID := by
    unfold Quic.Vlen.width
    omega
  have valueMax : Quic.Vlen.width value validValue ≤ 8 := width_le v
  have idMax : Quic.Vlen.width id validID ≤ 8 := width_le ident
  have widthWordNat : (widthWord value validValue).toNat = Quic.Vlen.width value validValue := by
    simp [widthWord, Nat.mod_eq_of_lt (by omega : Quic.Vlen.width value validValue < 2 ^ 64)]
  have short : Quic.Vput.encode (widthWord value validValue) (widthWord_valid value validValue) =
      [UInt8.ofNat (Quic.Vlen.width value validValue)] := by
    have small : Quic.Vlen.width value validValue < 64 := by omega
    simp [Quic.Vput.encode, Varint.encodeList, Varint.minWidth, Varint.encodeWithList,
      Varint.tailLength, widthWordNat, small, EthLib.Base.ByteOrder.toBE, EthLib.Base.ByteOrder.toBE.go]
  refine ⟨lengthValue.symm, ?_, ?_, ?_, ?_⟩
  · rw [short, lengthValue]
  · simp only [List.length_append, List.length_cons, List.length_nil, lengthValue, lengthID, short]
    omega
  · simp only [List.length_append, List.length_cons, List.length_nil, lengthValue, lengthID, short]
    omega
  · have sameLength : (⟨(Varint.encodeList v).length, by
        have := width_le v
        rw [encodeList_length]
        omega⟩ : Varint) = ⟨(widthWord value validValue).toNat, widthWord_valid value validValue⟩ := by
      apply Fin.ext
      exact lengthValue.trans widthWordNat.symm
    change result ident v available = _
    unfold result encode
    dsimp only
    rw [sameLength]
    rfl

end Quic.TPInt
