import EthLib.Serialization.DerHeader

namespace Quic.DerWrap

/-- X.690 §8.1.2.2 and the pinned ETHLIB low-tag-number reader's tag domain. -/
def PermittedTag (tag : UInt8) : Prop := tag.toNat % 32 ≠ 31 ∧ tag ≠ 0

/-- The minimum number of length octets for the supported range (X.690 §§8.1.3, 10.1). -/
def lengthOctets (n : Nat) : List UInt8 :=
  if n < 128 then [UInt8.ofNat n]
  else if n < 256 then [0x81, UInt8.ofNat n]
  else [0x82, UInt8.ofNat (n / 256), UInt8.ofNat n]

def header (tag : UInt8) (n : Nat) : List UInt8 :=
  tag :: lengthOctets n

/-- Encode one low-tag-number element containing the supplied octets, up to 65535 octets. -/
def reference (tag : UInt8) (content : List UInt8) : List UInt8 :=
  header tag content.length ++ content

def headerSize (n : Nat) : Nat :=
  if n < 128 then 2 else if n < 256 then 3 else 4

@[simp] theorem header_length (tag : UInt8) (n : Nat) :
    (header tag n).length = headerSize n := by
  unfold header lengthOctets headerSize
  split <;> simp_all
  split <;> simp_all

@[simp] theorem reference_length (tag : UInt8) (content : List UInt8) :
    (reference tag content).length = headerSize content.length + content.length := by
  simp [reference]

end Quic.DerWrap
