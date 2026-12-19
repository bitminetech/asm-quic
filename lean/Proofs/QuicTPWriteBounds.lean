import Reference.QuicTPWrite

namespace Quic.TPWrite
open EthLib.Networking.Quic

theorem singleByte (v : Varint) (small : v.val < 64) :
    Varint.encodeList v = [UInt8.ofNat v.val] := by
  simp [Varint.encodeList,Varint.minWidth,small,Varint.encodeWithList,Varint.tailLength]

theorem valueBound (v : Varint) : (Varint.encodeList v).length ≤ 8 := by
  rw [TPInt.encodeList_length]
  exact TPInt.width_le v

theorem intBound (id v : Varint) (small : id.val < 64) :
    (TPInt.encode id v).length ≤ 10 := by
  have bound := valueBound v
  simp only [TPInt.encode,List.length_append,singleByte id small,List.length_cons,List.length_nil]
  rw [singleByte _ (by dsimp;omega)]
  simp only [List.length_cons,List.length_nil]
  omega

theorem limitsBound (x : Input) : (limits x).length ≤ 54 := by
  have size : (TPInt.encode 3 1452).length = 4 := by decide +kernel
  have a := intBound 1 x.idle (by decide)
  have b := intBound 4 x.maxData (by decide)
  have c := intBound 5 x.streamData (by decide)
  have d := intBound 6 x.streamData (by decide)
  have e := intBound 8 x.maxStreams (by decide)
  simp only [limits,List.length_append,size]
  omega

theorem opaqueBytes (id : Varint) (body : List UInt8) (short : body.length ≤ 20)
    (small : id.val < 64) :
    opaqueField id body short = UInt8.ofNat id.val :: UInt8.ofNat body.length :: body := by
  rw [opaqueField,singleByte id small,singleByte _ (by dsimp;omega)]
  rfl

theorem wire (x : Input) (h : Valid x) :
    reference x h = limits x ++ [12,0,15,8] ++ x.source ++
      (if x.server then [0,UInt8.ofNat x.original.length] ++ x.original else []) := by
  rw [reference,opaqueBytes 12 _ _ (by decide),opaqueBytes 15 _ _ (by decide),
    opaqueBytes 0 _ _ (by decide),h.source]
  simp only [List.length_nil,List.append_assoc]
  rfl

theorem fits (x : Input) (h : Valid x) :
    (reference x h).length ≤ if x.server then 88 else 66 := by
  rw [wire]
  have := limitsBound x
  have := h.original
  split <;> simp only [List.length_append,List.length_cons,List.length_nil,h.source] <;> omega

end Quic.TPWrite
