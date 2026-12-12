import Reference.QuicDerNext

namespace Quic.DerTake

open EthLib.Serialization.Der (headerAt)

/-- A bounded ETHLIB DER header whose identifier is the requested octet.
Offsets are relative to the first byte of the supplied span. -/
def reference (input : ByteArray) (tag : UInt64) : Option DerNext.Content :=
  match headerAt input 0 input.size with
  | .ok h =>
    if h.tag.toNat = tag.toNat ∧ h.stop - h.start ≤ 65535 then
      some ⟨h.tag, h.start, h.stop⟩
    else none
  | .error _ => none

/-- The fixed-size output is written on success. -/
def outcome (input : ByteArray) (tag : UInt64) :
    BitVec 64 × Option (BitVec 64 × BitVec 64 × BitVec 64) :=
  match reference input tag with
  | none => (2, none)
  | some h => (0, some (BitVec.ofNat 64 h.tag.toNat,
      BitVec.ofNat 64 h.start, BitVec.ofNat 64 h.stop))

end Quic.DerTake
