import EthLib.Base.Bytes

namespace Quic.Zero

abbrev Address := BitVec 64
abbrev Byte := BitVec 8
abbrev ByteMemory := Address → Byte

def address (base : Address) (index : Nat) : Address := base + BitVec.ofNat 64 index

/-- Return an ETHLIB-packed vector of zero bytes. -/
def reference (count : Nat) : UInt64 × ByteArray :=
  (0, EthLib.Base.packBytes (Vector.replicate count (0 : UInt8)))

end Quic.Zero
