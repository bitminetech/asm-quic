import Init

namespace Quic.Room

/-- ByteList has a 24-byte header. Count measures published action bytes.
Reserve measures bytes held for a later action in the same step. -/
def available (size count reserve : Nat) : Nat := size - 24 - count - reserve

def word (size count reserve : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (available size.toNat count.toNat reserve.toNat)

end Quic.Room
