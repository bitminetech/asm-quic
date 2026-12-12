import Expected.QuicPbKeyReference

namespace Quic.PbKey

open EthLib.Networking.Encoding.Protobuf
open EthLib.Networking.Encoding.Varint

private theorem encodeSmall (n : Nat) (h : n < 128) :
    encode (UInt64.ofNat n) = [UInt8.ofNat n] := by
  have w : n < 2 ^ 64 := by omega
  simp [encode, encodeAux, maxLength, groupSize, payloadBits, Nat.mod_eq_of_lt w, h]

private theorem encodeTwo (kind : UInt8) (data : List UInt8)
    (hk : kind.toNat < 128) (hd : data.length < 128) :
    encodeRecords [⟨1, .varint (UInt64.ofNat kind.toNat)⟩,
      lenRecord 2 ⟨data.toArray⟩] =
      8 :: kind :: 18 :: UInt8.ofNat data.length :: data := by
  have ek : encode kind.toUInt64 = [kind] := by
    have h := encodeSmall kind.toNat hk
    simpa using h
  have e8 : encode 8 = [8] := by decide
  have e18 : encode 18 = [18] := by decide
  simp [encodeRecords, encodeRecord, encodeKey, encodeValue, Value.wireType, lenRecord,
    ByteArray.size, ek, e8, e18, encodeSmall _ hd]

theorem reference_correct : ReferenceExpected := by
  intro input
  rcases input with _ | ⟨key, _ | ⟨kind, _ | ⟨tag, _ | ⟨len, data⟩⟩⟩⟩
  all_goals simp only [headerResult, required, byte]
  all_goals first | rfl | skip
  simp only [outcome, reference, List.length_cons, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  have nk : key = 8 ↔ key.toNat = 8 := by rw [← UInt8.toNat_inj]; rfl
  have nt : tag = 18 ↔ tag.toNat = 18 := by rw [← UInt8.toNat_inj]; rfl
  have hn : ¬ data.length + 1 + 1 + 1 + 1 < 4 := by omega
  have hd : data.length + 1 + 1 + 1 + 1 - 4 = data.length := by omega
  by_cases hk : kind.toNat < 128
  · by_cases hl : data.length < 128
    · rw [encodeTwo kind data hk hl]
      have nl : len = UInt8.ofNat data.length ↔ len.toNat = data.length := by
        rw [← UInt8.toNat_inj]
        change (len.toNat = data.length % 256) ↔ _
        rw [Nat.mod_eq_of_lt (by omega : data.length < 256)]
      by_cases he : len.toNat = data.length <;>
      by_cases ht : key.toNat = 8 <;>
      by_cases hw : tag.toNat = 18 <;>
      by_cases hm : len.toNat < 128 <;>
      simp [hk, hl, route, hn, hd, nk, nt, nl, he, eq_comm (a := data.length), ht, hw, hm] <;> omega
    · by_cases he : len.toNat = data.length <;>
      by_cases ht : key.toNat = 8 <;>
      by_cases hw : tag.toNat = 18 <;>
      by_cases hm : len.toNat < 128 <;>
      simp [hk, hl, route, hn, hd, he, eq_comm (a := data.length), ht, hw, hm] <;> omega
  · by_cases ht : key.toNat = 8 <;> simp [hk, ht, route, hn]

end Quic.PbKey
