/-!
Source extraction from EthLib commit c8ebfeda63e6603abb6e4db4531f2888bc6b49ec.
EthLib/Networking/Quic/Packet.lean SHA-256:
6a3b8e9a3868ff314d321b4895f2efe5b944395c6280d315d476e5c8c71380ac
EthLib/Networking/Quic/Protection.lean SHA-256:
2e5968b118ce86fd963c27c8e36182eef60e809973fd2ee60cf91d6cd943427f

The pinned import closure reaches EthLib.Base.Bytes, which uses lemmas
unavailable in Lean 4.29.1. The two mask definitions and the self-contained
width alias below retain their source terms.
-/

namespace Quic.MaskHeader.Pinned

namespace Packet

abbrev PacketNumberLength := Fin 4

end Packet

/-- One byte's mask, with four low first-byte bits for long headers and five for short ones.

The offset and width select only the encoded packet number, RFC 9001 §5.4.1. -/
def maskByte (longHeader : Bool) (offset : Nat) (width : Packet.PacketNumberLength)
    (mask : Vector UInt8 5) (i : Nat) : UInt8 :=
  -- Figure 6: `packet[0] ^= mask[0] & 0x0f` for a long header, 4 bits masked.
  --
  -- For a short header, `packet[0] ^= mask[0] & 0x1f`, 5 bits masked.
  if i = 0 then mask[0] &&& (if longHeader then 0x0f else 0x1f)
  -- `packet[pn_offset:pn_offset+pn_length] ^= mask[1:1+pn_length]`.
  else if h : offset ≤ i ∧ i < offset + (width.val + 1) then
    mask[i - offset + 1]'(by omega)
  -- Every other byte is left as it is.
  else 0

/-- Apply the header mask without changing the ciphertext, RFC 9001 §5.4.1. -/
def applyMask (longHeader : Bool) (offset : Nat) (width : Packet.PacketNumberLength)
    (mask : Vector UInt8 5) (bytes : ByteArray) : ByteArray :=
  -- Each byte of the packet, XOR its byte of the mask.
  ⟨(bytes.data.toList.mapIdx fun i b => b ^^^ maskByte longHeader offset width mask i).toArray⟩

end Quic.MaskHeader.Pinned

namespace Quic.MaskHeader

def lane (word : BitVec 64) (i : Nat) : UInt8 :=
  UInt8.ofBitVec ((word >>> (i * 8)).truncate 8)

def bytes (word : BitVec 64) : ByteArray :=
  ⟨(List.range 8 |>.map (lane word)).toArray⟩

def maskBytes (word : BitVec 64) : Vector UInt8 5 :=
  Vector.ofFn fun i => lane word i.val

def maskedBytes (state mask : BitVec 64) (width : Pinned.Packet.PacketNumberLength) :
    ByteArray :=
  Pinned.applyMask ((lane state 0 &&& 0x80) != 0) 1 width (maskBytes mask) (bytes state)

end Quic.MaskHeader
