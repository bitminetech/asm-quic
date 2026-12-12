import EthLib.Networking.Encoding.Protobuf

namespace Quic.PbKey

open EthLib.Networking.Encoding.Protobuf (encodeRecords lenRecord)

/-- Canonical libp2p Type and Data records in ETHLIB's authentication field order.
The QUIC helper restricts the Type and Data length to single-octet varints. -/
def reference (input : List UInt8) : Option (UInt8 × Nat × Nat) :=
  match input with
  | _ :: kind :: _ :: _ :: data =>
    if kind.toNat < 128 ∧ data.length < 128 ∧
       input = encodeRecords [⟨1, .varint (UInt64.ofNat kind.toNat)⟩,
         lenRecord 2 ⟨data.toArray⟩] then
      some (kind, 4, data.length)
    else none
  | _ => none

def outcome (input : List UInt8) : BitVec 64 × Option (BitVec 64 × BitVec 64 × BitVec 64) :=
  match reference input with
  | none => (2, none)
  | some (kind, offset, length) =>
    (0, some (BitVec.ofNat 64 kind.toNat, BitVec.ofNat 64 offset, BitVec.ofNat 64 length))

end Quic.PbKey
