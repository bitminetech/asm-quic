import Proofs.QuicTPReadTruncatedID
import Proofs.QuicTPReadMalformed

namespace Quic.TPRead
open EthLib.Networking.Quic (Varint)

variable {x y xs ys : Wire} {id : Varint}

theorem decode_missing (w : Wire) :
    (Varint.decodeList w).toOption = none ↔ w = [] ∨ w.length < width w := by
  cases w with
  | nil => simp [Varint.decodeList,Except.toOption]
  | cons b bs =>
    rw [Varint.decodeList]
    split
    · rename_i size
      simp only [List.length_take] at size
      simp [Except.toOption,width]
      omega
    · rename_i size
      simp only [List.length_take] at size
      simp [width,Except.toOption,List.length_take]
      omega

theorem size_missing {c d : Context} (pub : PublicWire c d x y)
    (tag : (Varint.decodeList x).toOption = some (id,xs))
    (bad : (Varint.decodeList xs).toOption = none) :
    ∃ ys, (Varint.decodeList y).toOption = some (id,ys) ∧
      (Varint.decodeList ys).toOption = none ∧ xs.length = ys.length ∧ width xs = width ys := by
  obtain ⟨ys,right,len,_,wid⟩ := length_args pub tag
  refine ⟨ys,right,?_,len,wid⟩
  rw [decode_missing,← List.length_eq_zero_iff,← len,← wid,List.length_eq_zero_iff]
  exact (decode_missing xs).mp bad

theorem invalid_size (tag : (Varint.decodeList x).toOption = some (id,xs))
    (bad : (Varint.decodeList xs).toOption = none) : x ≠ [] ∧ field x = none := by
  constructor
  · intro empty
    rw [empty] at tag
    contradiction
  · simp [field,tag,bad]

theorem shortSizePair (c d : Context) :
    PublicWire c d [15,0x80] [15,0x81] ∧
    (Varint.decodeList [0x80]).toOption = none ∧
    (Varint.decodeList [0x81]).toOption = none := by
  exact ⟨.stop rfl rfl rfl,rfl,rfl⟩

end Quic.TPRead
