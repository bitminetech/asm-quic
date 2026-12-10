import Reference.QuicMaskHeader

namespace Quic.MaskHeader

def ValidWidth (width : BitVec 64) : Prop :=
  width = 1 ∨ width = 2 ∨ width = 3 ∨ width = 4

def widthOfWord (width : BitVec 64) : Pinned.Packet.PacketNumberLength :=
  ⟨(width.toNat - 1) % 4, Nat.mod_lt _ (by decide)⟩

def referenceWord (state width mask : BitVec 64) : BitVec 64 :=
  let result := maskedBytes state mask (widthOfWord width)
  (List.range 8).foldl (fun word i =>
    word ||| ((result[i]!).toBitVec.zeroExtend 64 <<< (8 * i))) 0

end Quic.MaskHeader
