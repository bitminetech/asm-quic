import EthLib.Base.ByteOrder

namespace Quic.CidPut

/-- The version-1 connection ID bound from EthLib's QUIC packet reader
    and Header.Valid at c8ebfeda63e6603abb6e4db4531f2888bc6b49ec. -/
def wireLimit : Nat := 20

/-- A validated QUIC connection ID, retaining bytes in their wire order. -/
structure ConnectionId where
  length : Nat
  bounded : length ≤ wireLimit
  bytes : Vector UInt8 length

/-- The local fixed-size record has a little-endian u64 length, followed
    by up to 20 wire bytes, then zero fill through the end of the record. -/
def encode (cid : ConnectionId) : Vector UInt8 32 :=
  Vector.ofFn fun i =>
    if h : i.val < 8 then
      (EthLib.Base.ByteOrder.toLE 8 cid.length)[i.val]'h
    else if h : i.val - 8 < cid.length then
      cid.bytes[i.val - 8]'h
    else
      0

def reference (cid : ConnectionId) : UInt64 × Vector UInt8 32 :=
  (0, encode cid)

end Quic.CidPut
