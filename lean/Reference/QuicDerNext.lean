import EthLib.Serialization.DerHeader

namespace Quic.DerNext

structure Content where
  tag : UInt8
  start : Nat
  stop : Nat
  deriving Repr, DecidableEq

/-- Report one ETHLIB DER header at offset zero, subject to the QUIC content
limit. Malformed or truncated input leaves the output unwritten. -/
def reference (input : ByteArray) : Option Content :=
  match EthLib.Serialization.Der.headerAt input 0 input.size with
  | .ok header =>
    if header.stop - header.start ≤ 0xffff then
      some ⟨header.tag, header.start, header.stop⟩
    else none
  | .error _ => none

/-- The ABI returns status 2 on rejection and writes the three u64 words only
on success. Both offsets are relative to the first DER byte. -/
def outcome (input : ByteArray) : BitVec 64 × Option (BitVec 64 × BitVec 64 × BitVec 64) :=
  match reference input with
  | none => (2, none)
  | some content => (0, some (BitVec.ofNat 64 content.tag.toNat,
      BitVec.ofNat 64 content.start, BitVec.ofNat 64 content.stop))

end Quic.DerNext
