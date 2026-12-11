import EthLib.Base.Bytes

namespace Quic.Copy

abbrev Address := BitVec 64
abbrev Byte := BitVec 8
abbrev ByteMemory := Address → Byte

def address (base : Address) (index : Nat) : Address := base + BitVec.ofNat 64 index

/-- Snapshot the independently accessible source extent in address order. -/
def snapshot (memory : ByteMemory) (src : Address) (extent : Nat) : Vector UInt8 extent :=
  Vector.ofFn fun i => UInt8.ofBitVec (memory (address src i.val))

/-- Return the ETHLIB byte span of the source at entry. -/
def reference (memory : ByteMemory) (src : Address) (extent count : Nat)
    (room : count ≤ extent) : UInt64 × ByteArray :=
  let bytes := EthLib.Base.packBytes (snapshot memory src extent)
  (0, EthLib.Base.packBytes (EthLib.Base.readBytes bytes 0 count (by
    simpa [bytes, EthLib.Base.packBytes, ByteArray.size] using room)))

end Quic.Copy
