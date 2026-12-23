import Reference.QuicHpMask
import Reference.QuicMaskHeader

namespace Quic.Unprotect
open Quic.MaskHeader.Pinned

abbrev PacketBytes := Nat → UInt8
abbrev Block := Vector UInt8 16

def sample (packet : PacketBytes) (offset : Nat) : Block :=
  Vector.ofFn fun i => packet (offset + 4 + i.val)

def width (first mask : UInt8) : Packet.PacketNumberLength :=
  ⟨(first ^^^ mask).toNat % 4, Nat.mod_lt _ (by decide)⟩

def unmask (packet : PacketBytes) (offset : Nat) (mask : Vector UInt8 5) : PacketBytes :=
  let first := packet 0
  let n := width first mask[0]
  fun i => packet i ^^^ maskByte ((first &&& 0x80) != 0) offset n mask i

/-- The sample must fit even when the encoded packet number has only one byte.
The first byte takes priority if the caller supplies offset zero. -/
def result (key : Block) (packet : PacketBytes) (offset total : Nat) : Nat × PacketBytes :=
  if offset + 20 ≤ total then
    (0, unmask packet offset (Quic.HpMask.pinnedAesHeaderMask key (sample packet offset)))
  else (3, packet)

end Quic.Unprotect
