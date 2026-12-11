import Init.Data.BitVec.Lemmas

namespace Quic.HeapRoom

def headerBytes : Nat := 16

def ValidOrder (order : BitVec 32) : Prop := 6 ≤ order.toNat ∧ order.toNat ≤ 40

/-- Payload capacity of a buddy block whose total extent is 2^order. -/
def room (order : BitVec 32) : Nat := 2 ^ order.toNat - headerBytes

def result (order : BitVec 32) : BitVec 64 := BitVec.ofNat 64 (room order)

def sentOffset : Nat := 2192

def capacityOffset : Nat := 2200

def sentRecordBytes : Nat := 128

end Quic.HeapRoom
