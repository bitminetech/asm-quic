import EthLib.Base.Bytes

namespace Quic.Equal

abbrev Address := BitVec 64
abbrev ByteMemory := Address → BitVec 8

def address (base : Address) (offset : Nat) : Address :=
  base + BitVec.ofNat 64 offset

def span (memory : ByteMemory) (base : Address) (count : Nat) : Vector UInt8 count :=
  let bytes := EthLib.Base.packBytes (Vector.ofFn
    (fun i : Fin count => UInt8.ofBitVec (memory (address base i))))
  EthLib.Base.readBytes bytes 0 count (by simp [bytes, EthLib.Base.packBytes, ByteArray.size])

/-- QUIC's fixed-count comparison of the two entry spans read by ETHLIB. -/
def reference (memory : ByteMemory) (a b : Address) (count : Nat) :
    BitVec 64 × BitVec 64 :=
  (0, if span memory a count = span memory b count then 1 else 0)

end Quic.Equal
